-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Bound, which agda2hs compiles.)
--
-- boundSwitches, sound: run from the function's
-- entry, the blocks Anamorph.Flow.Bound's boundStep gives do what the
-- input does, the same run: the same calls in the same order, ending the
-- same way in the same state.
--
-- A key is dropped only where the index never has it. Too wide for its
-- bits: the index is typed, so its value is below them (range). Every way
-- in: the run came to the block from one before it, which ended in a test;
-- the check found that test, with what that block set (its bindings of
-- values now, Cases.Env's knownAll) and what this one sets (setsR) put in,
-- the index's register the key, a constant going elsewhere. Were the index
-- the key there, the test would have had that value, and gone elsewhere.
-- The entry has no way in that the check may count on: there only the
-- width drops a key.
--
-- The premises are Dse's: of each statement, what a call reads and changes
-- and a register write well typed (AllCalls); the float operations of the
-- evaluator the simplifier uses, the model's (FloatsOK).
module Anamorph.Flow.Bound.Sound where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _,_,_; _<_)
open import Haskell.Prim using (magic)
open import Haskell.Data.Maybe using (fromMaybe)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
import Data.Nat.Base as ℕ
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Law.Eq.Def using (equality; equality')
open import Haskell.Law.Eq.Instances using (iLawfulEqInteger; iLawfulEqList; iLawfulEqChar)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits; _∶_; tReg)
open import Anamorph.IR.Range using (range)
open import Anamorph.IR.Cases using (case-in)
open import Anamorph.IR.EvalI using (MachineI; bitsI; mod2I; nonzeroI)
open import Anamorph.IR.EvalI.Model using (mod2I-okW; not-same)
open import Anamorph.IR.Simplify using (simplifyT)
open import Anamorph.IR.Simplify.Typing using (eqW-sound)
open import Anamorph.IR.Simplify.Value.Base using (run)
import Anamorph.IR.Simplify.Value as V
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-id)
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Flow.Live.Step
open import Anamorph.Flow.Live.Parts using (FloatsOK; fl)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Prop using (Env; substWith)
open import Anamorph.Flow.Prop.Subst using (_∈R_; val; module Values)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws using (not-T; T≢F; if-T; if-F; bool)
open import Anamorph.Prim.Names.Maps
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)
open import Anamorph.Flow.Cases using (typedE; substR; knownAll; setsR; inRange)
open import Anamorph.Flow.Cases.Typed using (typedE-ok)
open import Anamorph.Flow.Cases.Conds using (in-elem; inRange-T)
open import Anamorph.Flow.Cases.Env using (module CEnv)
open import Anamorph.Flow.Cases.Sound.Base using (hj-inj; b-&&-l; b-&&-r; all-in; lookup-key)
open import Anamorph.Flow.Bound

-- ---------------------------------------------------------------------------
-- The cases trimmed: where a value not dropped goes

neq-by : ∀ (p : Integer → Bool) (v y : Integer) → p v ≡ True → p y ≡ False → (c : Bool) → (v == y) ≡ c → (v == y) ≡ False
neq-by p v y pv py True  c = magic (T≢F (subst (λ z → p z ≡ True) (equality v y c) pv) py)
neq-by p v y pv py False c = c

elem-filter-by : ∀ (p : Integer → Bool) (v y : Integer) (ys : List Integer) → p v ≡ True
               → elem v (filter p ys) ≡ elem v ys → (b : Bool) → p y ≡ b
               → elem v (filter p (y ∷ ys)) ≡ elem v (y ∷ ys)
elem-filter-by p v y ys pv ih True  e =
  subst (λ z → elem v (if z then y ∷ filter p ys else filter p ys) ≡ elem v (y ∷ ys)) (sym e) (cong ((v == y) ||_) ih)
elem-filter-by p v y ys pv ih False e =
  subst (λ z → elem v (if z then y ∷ filter p ys else filter p ys) ≡ elem v (y ∷ ys)) (sym e)
        (trans ih (cong (_|| elem v ys) (sym (neq-by p v y pv e (v == y) refl))))

-- A filter that keeps v keeps whether v is there.
elem-filter : ∀ (p : Integer → Bool) (v : Integer) (ys : List Integer) → p v ≡ True → elem v (filter p ys) ≡ elem v ys
elem-filter p v []       pv = refl
elem-filter p v (y ∷ ys) pv = elem-filter-by p v y ys pv (elem-filter p v ys pv) (p y) refl

arm-keep : ∀ (fs : List Integer) t rest v → armFor (keepArm fs t rest) v ≡ (if elem v fs then HM.Just t else armFor rest v)
arm-keep []       t rest v = refl
arm-keep (k ∷ ks) t rest v = refl

arm-trim : ∀ (dr : Integer → Bool) arms v → dr v ≡ False → armFor (trimArms dr arms) v ≡ armFor arms v
arm-trim dr []                   v h = refl
arm-trim dr ((ks HT., t) ∷ arms) v h =
  trans (arm-keep (filter (λ k → not (dr k)) ks) t (trimArms dr arms) v)
        (cong₂ (λ b m → if b then HM.Just t else m) (elem-filter (λ k → not (dr k)) v ks (cong not h)) (arm-trim dr arms v h))

-- The cases trimmed send a value not dropped where they did.
case-trim : ∀ (dr : Integer → Bool) cs v → dr v ≡ False → caseFor (trimCases dr cs) v ≡ caseFor cs v
case-trim dr (MkCases arms HM.Nothing)  v h = cong (λ m → orElse m HM.Nothing) (arm-trim dr arms v h)
case-trim dr (MkCases arms (HM.Just d)) v h = refl

-- ---------------------------------------------------------------------------
-- Small things

&&-F : ∀ (a : Bool) → (a && False) ≡ False
&&-F True  = refl
&&-F False = refl

-- The register isReg names: its name and its width.
is-name : ∀ r q → isReg r q ≡ True → regName q ≡ regName r
is-name r q h = equality (regName q) (regName r) (b-&&-l _ _ h)

is-width : ∀ r q → isReg r q ≡ True → regW q ≡ regW r
is-width r q h = eqW-sound (regW q) (regW r) (b-&&-r _ _ h)

-- The blocks trimmed, by address.
keys-trim : ∀ (g : Block → Block) → (∀ b → bStart (g b) ≡ bStart b) → ∀ xs
          → map (λ b → (bStart b HT., b)) (map g xs) ≡ map (λ b → (bStart b HT., g b)) xs
keys-trim g hg []       = refl
keys-trim g hg (x ∷ xs) = cong₂ (λ k r → (k HT., g x) ∷ r) (hg x) (keys-trim g hg xs)

-- ---------------------------------------------------------------------------

module BoundSound (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) (FO : FloatsOK cfg F) where
  open RegFile RF
  open Run cfg F RF Wd
  open Steps cfg F RF Wd Wd
  open Graph cfg F RF Wd
  open CEnv cfg F RF Wd FO

  go-in : ∀ {σ t a} → Go σ t (goTo a) → In a (succsOf t)
  go-in gFall      = in-here
  go-in gGoto      = in-here
  go-in (gIfT _)   = in-here
  go-in (gIfF _)   = in-there in-here
  go-in (gSw {cs = cs} {v = v} {a = a} _ k) = case-in cs (+ v) a k

  -- The value of an index that is a register, or one widened, is the
  -- register's.
  base-val : ∀ {σ v} x r → baseOf x ≡ HM.Just r → evalS σ x ≡ just v → evalS σ (RegE r) ≡ just v
  base-val (RegE q)          r refl ev = ev
  base-val (ZExt w (RegE q)) r refl ev = ev
  base-val (Const _ _)       r ()   ev
  base-val (MemE _ _)        r ()   ev
  base-val (Bin _ _ _)       r ()   ev
  base-val (Shift _ _ _)     r ()   ev
  base-val (Rel _ _ _)       r ()   ev
  base-val (Logic _ _ _)     r ()   ev
  base-val (Not _)           r ()   ev
  base-val (Un _ _)          r ()   ev
  base-val (SExt _ _)        r ()   ev
  base-val (Trunc _ _)       r ()   ev
  base-val (Sel _ _ _)       r ()   ev
  base-val (Unk _ _)         r ()   ev
  base-val (ZExt w (Const _ _))   r () ev
  base-val (ZExt w (MemE _ _))    r () ev
  base-val (ZExt w (Bin _ _ _))   r () ev
  base-val (ZExt w (Shift _ _ _)) r () ev
  base-val (ZExt w (Rel _ _ _))   r () ev
  base-val (ZExt w (Logic _ _ _)) r () ev
  base-val (ZExt w (Not _))       r () ev
  base-val (ZExt w (Un _ _))      r () ev
  base-val (ZExt w (ZExt _ _))    r () ev
  base-val (ZExt w (SExt _ _))    r () ev
  base-val (ZExt w (Trunc _ _))   r () ev
  base-val (ZExt w (Sel _ _ _))   r () ev
  base-val (ZExt w (Unk _ _))     r () ev

  -- r, the key, in place of the register: of its width, and its value.
  key-w : ∀ r k q → (c : Bool) → isReg r q ≡ c → widthOf (val (atKey r k) q) ≡ regW q
  key-w r k q True  c = subst (λ b → widthOf (fromMaybe (RegE q) (if b then HM.Just (Const (regW r) k) else HM.Nothing)) ≡ regW q) (sym c)
                              (sym (is-width r q c))
  key-w r k q False c = subst (λ b → widthOf (fromMaybe (RegE q) (if b then HM.Just (Const (regW r) k) else HM.Nothing)) ≡ regW q) (sym c) refl

  key-v : ∀ {σ v} r q → evalS σ (RegE r) ≡ just v → (c : Bool) → isReg r q ≡ c
        → evalS σ (val (atKey r (+ v)) q) ≡ evalS σ (RegE q)
  key-v {σ} {v} r q ev True  c =
    subst (λ b → evalS σ (fromMaybe (RegE q) (if b then HM.Just (Const (regW r) (+ v)) else HM.Nothing)) ≡ evalS σ (RegE q)) (sym c)
      (trans (cong just (mod2-id (bits (regW r)) (range (mach F σ) (tReg {r}) ev)))
             (trans (sym ev) (cong₂ (λ w n → just (mod2 (bits w) (regs σ n))) (sym (is-width r q c)) (sym (is-name r q c)))))
  key-v {σ} {v} r q ev False c =
    subst (λ b → evalS σ (fromMaybe (RegE q) (if b then HM.Just (Const (regW r) (+ v)) else HM.Nothing)) ≡ evalS σ (RegE q)) (sym c) refl

  -- The test with the register the key has the test's value, where the
  -- register has the key's.
  key-subst : ∀ {σ v} r c → evalS σ (RegE r) ≡ just v → evalS σ (substWith (atKey r (+ v)) c) ≡ evalS σ c
  key-subst {σ} {v} r c ev =
    Values.eval-subst (atKey r (+ v)) F σ σ (λ _ → refl) c
      (λ q _ → key-w r (+ v) q (isReg r q) refl) (λ q _ → key-v r q ev (isReg r q) refl)

  -- Where the test went, if it was the constant the check found.
  away-u : ∀ s t n u → awayVal s t n (HM.Just (+ u)) ≡ True
         → (Σ ℕ (λ u′ → u ≡ ℕ.suc u′) × s ≡ t) ⊎ (u ≡ 0 × s ≡ n) → ⊥
  away-u s .s n .(ℕ.suc u′) av (inj₁ ((u′ , refl) , refl)) = T≢F (equality' s s refl) (not-T av)
  away-u s t .s .0          av (inj₂ (refl , refl))        = T≢F (equality' s s refl) (not-T av)

  just-ℕ : ∀ {a b : ℕ} → just a ≡ just b → a ≡ b
  just-ℕ refl = refl

  away-lit : ∀ {σ u} s t n e′ → evalS σ e′ ≡ just u → awayVal s t n (litOf e′) ≡ True
           → (Σ ℕ (λ u′ → u ≡ ℕ.suc u′) × s ≡ t) ⊎ (u ≡ 0 × s ≡ n) → ⊥
  away-lit {u = u} s t n (Const w k) ev av d =
    away-u s t n u (subst (λ z → awayVal s t n (HM.Just z) ≡ True) (trans (mod2I-okW w k) (cong +_ (just-ℕ ev))) av) d
  away-lit s t n (RegE _)      ev () d
  away-lit s t n (MemE _ _)    ev () d
  away-lit s t n (Bin _ _ _)   ev () d
  away-lit s t n (Shift _ _ _) ev () d
  away-lit s t n (Rel _ _ _)   ev () d
  away-lit s t n (Logic _ _ _) ev () d
  away-lit s t n (Not _)       ev () d
  away-lit s t n (Un _ _)      ev () d
  away-lit s t n (ZExt _ _)    ev () d
  away-lit s t n (SExt _ _)    ev () d
  away-lit s t n (Trunc _ _)   ev () d
  away-lit s t n (Sel _ _ _)   ev () d
  away-lit s t n (Unk _ _)     ev () d

  -- The test's way into s, for the key v: the check's constant, were the
  -- index v. σ: at the end of the block before (its bindings K), the test
  -- c's value u, the run went to s.
  module Way {σ : St} {envp : Env} (o : Ok (regs σ)) (K : EnvOK envp σ σ) (s : Integer) (c : Expr) (t n : Integer) (u : ℕ)
             (ec : evalS σ c ≡ just u) (dir : (Σ ℕ (λ u′ → u ≡ ℕ.suc u′) × s ≡ t) ⊎ (u ≡ 0 × s ≡ n)) where

    w-reg : ∀ v (mc : HM.Maybe Expr) → substR MI envp [] c ≡ mc → ∀ (mr : HM.Maybe Reg) → (∀ r → mr ≡ HM.Just r → evalS σ (RegE r) ≡ just v)
          → awayReg MI s (+ v) t n mc mr ≡ True → ⊥
    w-reg v HM.Nothing   hc mr        hr ()
    w-reg v (HM.Just c2) hc HM.Nothing hr ()
    w-reg v (HM.Just c2) hc (HM.Just r) hr h =
      away-lit s t n (simplifyT MI (substWith (atKey r (+ v)) c2))
        (run (V.simplifyT-ok (mach F σ) (fl FO σ) MI (CA σ) (substWith (atKey r (+ v)) c2)
                             (typedE-ok (substWith (atKey r (+ v)) c2) (b-&&-l _ _ h)))
             (trans (key-subst r c2 (hr r refl)) (n-val (subR-v K (clean-refl σ) (λ _ → refl) c hc ec))))
        (b-&&-r _ _ h) dir

    w-idx : ∀ {env2 d2 σ2} e v → EnvOK env2 σ σ2 → Clean d2 σ σ2 → SameMem σ2 σ → evalS σ2 e ≡ just v
          → (mx : HM.Maybe Expr) → substR MI env2 d2 e ≡ mx → awayIdx MI s (+ v) c t n envp mx ≡ True → ⊥
    w-idx e v K2 c2 hm ev HM.Nothing   hx ()
    w-idx e v K2 c2 hm ev (HM.Just x2) hx h =
      w-reg v (substR MI envp [] c) refl (baseOf x2)
        (λ r hb → base-val x2 r hb (n-val (subR-v K2 c2 hm e hx ev))) h

    w-res : ∀ {σ2 es2 env2 d2} e v → evalS σ2 e ≡ just v → RegRes [] σ σ env2 d2 σ2 es2
          → awayIdx MI s (+ v) c t n envp (substR MI env2 d2 e) ≡ True → ⊥
    w-res {env2 = env2} {d2} e v ev R h = w-idx e v (r-env R) (r-clean R) (r-mem R) ev (substR MI env2 d2 e) refl h

    w-sets : ∀ {σ2 es2} e v ss2 → AllCalls ss2 → Exec σ ss2 σ2 es2 → evalS σ2 e ≡ just v
           → (ms : HM.Maybe (Env HT.× List String)) → setsR cfg envp [] ss2 ≡ ms
           → awaySets cfg s (+ v) e c t n envp ms ≡ True → ⊥
    w-sets e v ss2 cl x ev HM.Nothing                hs ()
    w-sets e v ss2 cl x ev (HM.Just (env2 HT., d2)) hs h =
      -- (L empty: nothing asked of what is live)
      w-res e v ev (setsR-ok [] envp [] ss2 hs cl o K (clean-refl σ) (λ _ → refl) (λ _ _ _ ()) x) h

  -- -------------------------------------------------------------------------
  -- A function's blocks

  module Inst (bs : List Block) (entry : Integer) (kept : AddrMap (List Integer))
              (calls : ∀ b → In b bs → AllCalls (bStmts b)) where

    byB : AddrMap Block
    byB = byAddr bs

    tr : Block → Block
    tr = trimBlock cfg bs entry kept

    us : List Block
    us = boundStep cfg entry kept bs

    DR : Block → Expr → Integer → Bool
    DR b e = dropK cfg bs entry (lookupM (bStart b) kept) (bStart b) e (bStmts b)

    found : ∀ a b → lookupM a byB ≡ HM.Just b → lookupM a (byAddr us) ≡ HM.Just (tr b)
    found a b h = trans (cong (λ m → lookupM a (fromListM m)) (keys-trim tr (λ _ → refl) bs)) (lookup-keyed-just bStart tr a bs b h)

    missing : ∀ a → lookupM a byB ≡ HM.Nothing → lookupM a (byAddr us) ≡ HM.Nothing
    missing a h = trans (cong (λ m → lookupM a (fromListM m)) (keys-trim tr (λ _ → refl) bs))
                        (trans (lookup-keyed bStart tr a bs) (cong (fmapM tr) h))

    calls-at : ∀ a b → lookupM a byB ≡ HM.Just b → AllCalls (bStmts b)
    calls-at a b h = calls b (lookup-in bStart a bs b h)

    -- What a run that comes to a from σ never has: a key dropped there.
    Good : Integer → St → Set
    Good a σ = ∀ b {σ′ es} e cs v → lookupM a byB ≡ HM.Just b → Exec σ (bStmts b) σ′ es → bTerm b ≡ TSwitch e cs
             → evalS σ′ e ≡ just v → DR b e (+ v) ≡ False

    -- A block's end goes as before where its index is not dropped.
    go-trim : ∀ {σ nx} b t → (∀ e cs v → t ≡ TSwitch e cs → evalS σ e ≡ just v → DR b e (+ v) ≡ False)
            → Go σ t nx → Go σ (trimTerm cfg bs entry (lookupM (bStart b) kept) (bStart b) (bStmts b) t) nx
    go-trim b (TRet _)       h gRet     = gRet
    go-trim b TEnd           h gEnd     = gEnd
    go-trim b (TFall _)      h gFall    = gFall
    go-trim b (TGoto _)      h gGoto    = gGoto
    go-trim b (TIf _ _ _)    h (gIfT x) = gIfT x
    go-trim b (TIf _ _ _)    h (gIfF x) = gIfF x
    go-trim b (TSwitch e cs) h (gSw {v = v} ev k) = gSw ev (trans (case-trim (DR b e) cs (+ v) (h e cs v refl ev)) k)

    -- Not too wide: the index is typed, so below its bits.
    out-F : ∀ {σ} e v → evalS σ e ≡ just v → (c : Bool) → typedE e ≡ c → outRange e (+ v) ≡ False
    out-F e v ev False c = cong (_&& not (inRange e (+ v))) c
    out-F {σ} e v ev True c =
      trans (cong (_&& not (inRange e (+ v))) c) (cong not (inRange-T e v (range (mach F σ) (typedE-ok e c) ev)))

    drop-by : ∀ (m : HM.Maybe (List Integer)) s e ss k → never cfg bs entry s e ss k ≡ False → dropK cfg bs entry m s e ss k ≡ False
    drop-by HM.Nothing   s e ss k h = refl
    drop-by (HM.Just ks) s e ss k h = trans (cong (not (elem k ks) &&_) h) (&&-F (not (elem k ks)))

    drop-F : ∀ {σ} b e v → evalS σ e ≡ just v → (not (bStart b == entry) && all (noWay cfg (bStart b) (+ v) e (bStmts b)) bs) ≡ False
           → DR b e (+ v) ≡ False
    drop-F b e v ev hw = drop-by (lookupM (bStart b) kept) (bStart b) e (bStmts b) (+ v) (cong₂ _||_ (out-F e v ev (typedE e) refl) hw)

    -- At the entry: no way in counts.
    good-entry : ∀ σ → Good entry σ
    good-entry σ b e cs v h x eq ev =
      drop-F b e v ev (trans (cong (λ k → not (k == entry) && all (noWay cfg (bStart b) (+ v) e (bStmts b)) bs) (lookup-key entry bs b h))
                             (cong (λ z → not z && all (noWay cfg (bStart b) (+ v) e (bStmts b)) bs) (equality' entry entry refl)))

    -- Come from the block before: of the keys dropped at a2, none.
    way-term : ∀ {σ σ2 es2} a2 b2 → lookupM a2 byB ≡ HM.Just b2 → Exec σ (bStmts b2) σ2 es2 → ∀ e v → evalS σ2 e ≡ just v
             → ∀ ssp → Ok (regs σ) → EnvOK (knownAll cfg emptyNM ssp) σ σ
             → ∀ t → Go σ t (goTo a2) → awayTerm cfg (bStart b2) (+ v) e (bStmts b2) ssp t ≡ True → ⊥
    way-term a2 b2 h2 x2 e v ev ssp o K (TIf c t n) (gIfT {v = u′} ec) h =
      Way.w-sets o K (bStart b2) c t n (ℕ.suc u′) ec (inj₁ ((u′ , refl) , lookup-key a2 bs b2 h2))
                 e v (bStmts b2) (calls-at a2 b2 h2) x2 ev (setsR cfg (knownAll cfg emptyNM ssp) [] (bStmts b2)) refl h
    way-term a2 b2 h2 x2 e v ev ssp o K (TIf c t n) (gIfF ec) h =
      Way.w-sets o K (bStart b2) c t n 0 ec (inj₂ (refl , lookup-key a2 bs b2 h2))
                 e v (bStmts b2) (calls-at a2 b2 h2) x2 ev (setsR cfg (knownAll cfg emptyNM ssp) [] (bStmts b2)) refl h
    way-term a2 b2 h2 x2 e v ev ssp o K (TRet _)      g ()
    way-term a2 b2 h2 x2 e v ev ssp o K TEnd          g ()
    way-term a2 b2 h2 x2 e v ev ssp o K (TFall _)     g ()
    way-term a2 b2 h2 x2 e v ev ssp o K (TGoto _)     g ()
    way-term a2 b2 h2 x2 e v ev ssp o K (TSwitch _ _) g ()

    way-no : ∀ {σ σ2 es2} a2 b2 → lookupM a2 byB ≡ HM.Just b2 → Exec σ (bStmts b2) σ2 es2 → ∀ e v → evalS σ2 e ≡ just v
           → ∀ bp → Ok (regs σ) → EnvOK (knownAll cfg emptyNM (bStmts bp)) σ σ → Go σ (bTerm bp) (goTo a2)
           → noWay cfg (bStart b2) (+ v) e (bStmts b2) bp ≡ True → ⊥
    way-no a2 b2 h2 x2 e v ev bp o K g h =
      way-term a2 b2 h2 x2 e v ev (bStmts bp) o K (bTerm bp) g
        (trans (sym (cong (λ z → not z || awayTerm cfg (bStart b2) (+ v) e (bStmts b2) (bStmts bp) (bTerm bp))
                          (in-elem (bStart b2) (succsOf (bTerm bp))
                                   (subst (λ z → In z (succsOf (bTerm bp))) (sym (lookup-key a2 bs b2 h2)) (go-in g)))))
               h)

    nw-by : ∀ {σ σ2 es2} a2 b2 → lookupM a2 byB ≡ HM.Just b2 → Exec σ (bStmts b2) σ2 es2 → ∀ e v → evalS σ2 e ≡ just v
          → ∀ ap bp → lookupM ap byB ≡ HM.Just bp → Ok (regs σ) → EnvOK (knownAll cfg emptyNM (bStmts bp)) σ σ → Go σ (bTerm bp) (goTo a2)
          → (c : Bool) → (not (bStart b2 == entry) && all (noWay cfg (bStart b2) (+ v) e (bStmts b2)) bs) ≡ c
          → (not (bStart b2 == entry) && all (noWay cfg (bStart b2) (+ v) e (bStmts b2)) bs) ≡ False
    nw-by a2 b2 h2 x2 e v ev ap bp hp o K g False c = c
    nw-by a2 b2 h2 x2 e v ev ap bp hp o K g True  c =
      magic (way-no a2 b2 h2 x2 e v ev bp o K g
               (all-in (noWay cfg (bStart b2) (+ v) e (bStmts b2)) bs (b-&&-r _ _ c) bp (lookup-in bStart ap bs bp hp)))

    -- Coming to a2 from the block bp at ap, ending in σ.
    good-arrive : ∀ {σ} ap bp → lookupM ap byB ≡ HM.Just bp → Ok (regs σ) → EnvOK (knownAll cfg emptyNM (bStmts bp)) σ σ
                → ∀ a2 → Go σ (bTerm bp) (goTo a2) → Good a2 σ
    good-arrive ap bp hp o K a2 g b2 e cs v h2 x2 eq ev =
      drop-F b2 e v ev (nw-by a2 b2 h2 x2 e v ev ap bp hp o K g _ refl)

    -- -----------------------------------------------------------------------
    -- The runs: the same

    mutual
      sim : ∀ {a σ e fin} → Ok (regs σ) → Good a σ → Runs bs a σ e fin → Runs us a σ e fin
      sim o g rCut = rCut
      sim {a} o g (rOut h) = rOut (missing a h)
      sim {a} o g (rStop {b = b} h x) = rStop (found a b h) x
      sim {a} o g (rStopIn {b = b} h c) = rStopIn (found a b h) c
      sim {a} {σ} o g (rBlock {b = b} h x gb th) =
        sim-blk a b h x gb th (go-trim b (bTerm b) (λ e cs v eq ev → g b e cs v h x eq ev) gb)
          (knownAll-ok emptyNM (bStmts b) o (calls-at a b h) (empty-ok σ σ) x)

      sim-blk : ∀ {σ σ′ es e′ nx fin} a b → lookupM a byB ≡ HM.Just b → Exec σ (bStmts b) σ′ es → Go σ′ (bTerm b) nx
              → Then bs nx σ′ e′ fin → Go σ′ (bTerm (tr b)) nx
              → EnvOK (knownAll cfg emptyNM (bStmts b)) σ′ σ′ × Ok (regs σ′) → Runs us a σ (es ++ˡ e′) fin
      sim-blk a b h x gb th gt (K , o′) = rBlock (found a b h) x gt (sim-then a b h o′ K gb th)

      sim-then : ∀ {σ nx e fin} a b → lookupM a byB ≡ HM.Just b → Ok (regs σ) → EnvOK (knownAll cfg emptyNM (bStmts b)) σ σ
               → Go σ (bTerm b) nx → Then bs nx σ e fin → Then us nx σ e fin
      sim-then a b h o K gb (tTo {a = a2} r) = tTo (sim o (good-arrive a b h o K a2 gb) r)
      sim-then a b h o K gb tRet             = tRet
      sim-then a b h o K gb tEnd             = tEnd

    bound-ok : ∀ {σ e fin} → Ok (regs σ) → Runs bs entry σ e fin → Runs us entry σ e fin
    bound-ok {σ} o r = sim o (good-entry σ) r

  -- boundSwitches's step is sound: run from the entry, the blocks with the
  -- keys dropped do what the blocks did, the same run.
  bound-sound : ∀ bs entry kept → (∀ b → In b bs → AllCalls (bStmts b))
              → ∀ {σ e fin} → Ok (regs σ) → Runs bs entry σ e fin → Runs (boundStep cfg entry kept bs) entry σ e fin
  bound-sound bs entry kept calls = Inst.bound-ok bs entry kept calls
