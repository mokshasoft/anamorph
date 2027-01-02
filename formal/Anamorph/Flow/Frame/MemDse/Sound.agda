-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Frame.MemDse, which agda2hs compiles.)
--
-- memDse, sound: a run of a function's blocks, from a
-- state, is one of what memDse makes of them, from a state the same, to
-- an end the same (Sem.Same's Sm: every register, all of memory).
--
-- Between the dropped store and the one that overwrites it, the two
-- memories are the same but at the dropped store's bytes (`Pend`): the
-- statements between read no memory, and write no register the address
-- reads, so they do the same in both (a store between too: kept) and the
-- address keeps its value; the store over the same bytes writes those in
-- both, and then the two memories are the same again.
module Anamorph.Flow.Frame.MemDse.Sound where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; String; List; []; _∷_; if_then_else_; maybe; elem)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Prim.List using (map)
open import Agda.Builtin.Unit using (⊤; tt)
import Data.Bool.Base as DB
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (foldr; upTo) renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (just)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat.Base as ℕ using (ℕ; _≡ᵇ_)
open import Data.Nat.DivMod using (_/_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt hiding (module Reads)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.Equal using (eqE)
open import Anamorph.IR.Equal.Sound using (eqE-sound)
open import Anamorph.IR.Simplify.Typing using (eqW-sound)
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Prop using (hasMem)
open import Anamorph.Flow.Target using (byAddr; lcAll; lcOverlaps; LiveCfg)
open import Anamorph.Flow.Live.Dse using (map-map)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval using (eval-same)
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut; goTo; module Graph)
open import Anamorph.Flow.Sem.Same using (module SameW)
open import Anamorph.Flow.Sem.Prog hiding (sp0Name)
open import Anamorph.Flow.Sem.SameLink using (module SameLink)
open import Anamorph.Flow.Fold.NoMem using (module NoMem)
open import Anamorph.Prim.Names using (lookupM; fromListM; memberN)
open import Anamorph.Flow.Frame.Sp using (sp0Name)
open import Anamorph.Prim.Names.Laws using (&&-T; ||-F; ∈-∷)
open import Anamorph.Prim.Names.Member using (_∈N_; _∉N_; keyed)
open import Anamorph.Prim.Names.Maps using (fmapM; lookup-keyed)
open import Anamorph.Flow.Frame.MemDse

-- ---------------------------------------------------------------------------
-- What the checks give.

not-T : ∀ {b : Bool} → not b ≡ True → b ≡ False
not-T {False} _ = refl

-- a statement that may come between
ow-asg : ∀ (c k : Bool) → maybe False (λ b → b || k) (if c then HM.Just False else HM.Nothing) ≡ True → c ≡ True × k ≡ True
ow-asg True  k h = refl , h
ow-asg False k ()

hits-or : ∀ ov ns n m → n ≡ m ⊎ n ∈N ns → memberN m ov ≡ False → hitsAny ov ns ≡ False → n ∉N ov
hits-or ov ns n .n (inj₁ refl) hm hs = hm
hits-or ov []       n m (inj₂ ()) hm hs
hits-or ov (k ∷ ns) n m (inj₂ i)  hm hs = hits-or ov ns n k (∈-∷ n k ns i) (HT.fst (||-F hs)) (HT.snd (||-F hs))

-- a name of the list none of those written
hits-miss : ∀ ov ns n → hitsAny ov ns ≡ False → n ∈N ns → n ∉N ov
hits-miss ov []       n h ()
hits-miss ov (m ∷ ns) n h i = hits-or ov ns n m (∈-∷ n m ns i) (HT.fst (||-F h)) (HT.snd (||-F h))

-- ---------------------------------------------------------------------------
-- What is compiled, memFast, is memDse: each statement's answer, given
-- once from the end, is the one memDse asks again.

mutual
  ov-eq : ∀ ov ss ns a w → overF ov ns a w ss (flagsOf ov ss) ≡ overwritten ov ns a w ss
  ov-eq ov []       ns a w = refl
  ov-eq ov (s ∷ ss) ns a w =
    cong₂ (λ m k → maybe False (λ b → b || k) m) (step-eq ov ns a w s ss) (ov-eq ov ss ns a w)

  step-eq : ∀ ov ns a w s ss → stepF ov ns a w s (deadF ov s ss (flagsOf ov ss)) ≡ stepOver ov ns a w s ss
  step-eq ov ns a w (Assign r e)     ss = refl
  step-eq ov ns a w (Store a2 e2)    ss =
    cong (λ d → if not (hasMem a2) && not (hasMem e2)
                then (if eqE a2 a && eqW (widthOf e2) w then HM.Just True else (if d then HM.Nothing else HM.Just False))
                else HM.Nothing)
         (dead-eq ov a2 e2 ss)
  step-eq ov ns a w Ret              ss = refl
  step-eq ov ns a w (Call _ _ _ _)   ss = refl
  step-eq ov ns a w (Goto _)         ss = refl
  step-eq ov ns a w (IfGoto _ _)     ss = refl
  step-eq ov ns a w (Switch _ _)     ss = refl
  step-eq ov ns a w (Intrinsic _)    ss = refl
  step-eq ov ns a w (Comment _)      ss = refl
  step-eq ov ns a w (Todo _ _)       ss = refl

  dead-eq : ∀ ov a e ss → deadF ov (Store a e) ss (flagsOf ov ss) ≡ deadStore ov a e ss
  dead-eq ov a e ss = cong (λ b → elem sp0Name (namesE a) && not (hasMem a) && b) (ov-eq ov ss (namesE a) a (widthOf e))

mem-eq : ∀ ov ss → memFast ov ss ≡ memDse ov ss
mem-eq ov []                       = refl
mem-eq ov (Store a e ∷ ss)         = cong₂ (λ d l → if d then l else Store a e ∷ l) (dead-eq ov a e ss) (mem-eq ov ss)
mem-eq ov (Assign r e ∷ ss)        = cong (Assign r e ∷_) (mem-eq ov ss)
mem-eq ov (Ret ∷ ss)               = cong (Ret ∷_) (mem-eq ov ss)
mem-eq ov (Call t c xs rs ∷ ss)    = cong (Call t c xs rs ∷_) (mem-eq ov ss)
mem-eq ov (Goto g ∷ ss)            = cong (Goto g ∷_) (mem-eq ov ss)
mem-eq ov (IfGoto c g ∷ ss)        = cong (IfGoto c g ∷_) (mem-eq ov ss)
mem-eq ov (Switch e gs ∷ ss)       = cong (Switch e gs ∷_) (mem-eq ov ss)
mem-eq ov (Intrinsic t ∷ ss)       = cong (Intrinsic t ∷_) (mem-eq ov ss)
mem-eq ov (Comment t ∷ ss)         = cong (Comment t ∷_) (mem-eq ov ss)
mem-eq ov (Todo t r ∷ ss)          = cong (Todo t r ∷_) (mem-eq ov ss)

-- ---------------------------------------------------------------------------
-- A store: what it writes, and what it does not.

module Shadow (cp : ℕ) where
  -- the address not one the bytes go to
  Miss : ℕ → ℕ → List ℕ → Set
  Miss y a []       = ⊤
  Miss y a (i ∷ is) = ((y ≡ᵇ mod2 64 (+ a ℤ.+ + i)) ≡ False) × Miss y a is

  if-f : ∀ {A : Set} (b : Bool) {x z : A} → b ≡ False → (DB.if b then x else z) ≡ z
  if-f False h = refl

  if-c : ∀ {A : Set} (b : Bool) {x z z′ : A} → (b ≡ False → z ≡ z′) → (DB.if b then x else z) ≡ (DB.if b then x else z′)
  if-c True  h = refl
  if-c False h = h refl

  puts-miss : ∀ a v (μ : ℕ → ℤ) y is → Miss y a is → foldr (putByte cp a v) μ is y ≡ μ y
  puts-miss a v μ y []       m       = refl
  puts-miss a v μ y (i ∷ is) (h , m) = trans (if-f (y ≡ᵇ mod2 64 (+ a ℤ.+ + i)) h) (puts-miss a v μ y is m)

  puts-top : ∀ a v (m₁ m₂ : ℕ → ℤ) y is → (Miss y a is → m₁ y ≡ m₂ y) → foldr (putByte cp a v) m₁ is y ≡ foldr (putByte cp a v) m₂ is y
  puts-top a v m₁ m₂ y []       h = h tt
  puts-top a v m₁ m₂ y (i ∷ is) h = if-c (y ≡ᵇ mod2 64 (+ a ℤ.+ + i)) (λ f → puts-top a v m₁ m₂ y is (λ m → h (f , m)))

  -- the cells a store of w bits writes (storeAt's)
  foot : W → List ℕ
  foot w = upTo (ℕ._⊔_ 1 (bits w / ℕ.suc cp))

-- ---------------------------------------------------------------------------
-- The blocks, by address, as the step makes them.

byAddr-mem : ∀ ov bs → byAddr (memDseB ov bs) ≡ keyed bStart (memBlock ov) bs
byAddr-mem ov bs = cong fromListM (map-map (λ b → (bStart b HT., b)) (memBlock ov) bs)

at-mem : ∀ ov bs a → lookupM a (byAddr (memDseB ov bs)) ≡ fmapM (memBlock ov) (lookupM a (byAddr bs))
at-mem ov bs a = trans (cong (lookupM a) (byAddr-mem ov bs)) (lookup-keyed bStart (memBlock ov) a bs)

at-just : ∀ ov bs a {b} → lookupM a (byAddr bs) ≡ HM.Just b → lookupM a (byAddr (memDseB ov bs)) ≡ HM.Just (memBlock ov b)
at-just ov bs a h = trans (at-mem ov bs a) (cong (fmapM (memBlock ov)) h)

at-none : ∀ ov bs a → lookupM a (byAddr bs) ≡ HM.Nothing → lookupM a (byAddr (memDseB ov bs)) ≡ HM.Nothing
at-none ov bs a h = trans (at-mem ov bs a) (cong (fmapM (memBlock ov)) h)

-- ---------------------------------------------------------------------------
-- A run of the blocks, one of the step's: from the input's world to the
-- output's, calls done alike (Sem.Same's SameWorld). `ov` covers what a
-- register's write may change.

module MemSound (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd Wd′ : World)
                (SW : SameW.SameWorld cfg F RF Wd Wd′)
                (ov : String → List String) (ovOk : ∀ x n → n ∉N ov x → n ∉N lcOverlaps cfg x) where
  open RegFile RF
  open SameW cfg F RF Wd Wd′
  open Shadow cp

  -- After the dropped store: the memories the same but at its bytes.
  record Pend (a : Expr) (w : W) (x : ℕ) (σ τ : St) : Set where
    constructor pend
    field
      p-regs : ∀ n → regs σ n ≡ regs τ n
      p-mem  : ∀ y → Miss y x (foot w) → bytes σ y ≡ bytes τ y
      p-ok₁  : Ok (regs σ)
      p-ok₂  : Ok (regs τ)
      p-nm   : hasMem a ≡ False
      p-at   : T.evalS τ a ≡ just x
  open Pend

  -- what reads no memory has one value in both
  evp : ∀ {a w x σ τ} → Pend a w x σ τ → ∀ e → hasMem e ≡ False → S.evalS σ e ≡ T.evalS τ e
  evp {σ = σ} {τ} q e h =
    trans (NoMem.nomem F (regs σ) (bytes σ) (bytes τ) e h) (eval-same F (st (regs σ) (bytes τ)) τ (λ _ → refl) e (λ n _ → p-regs q n))

  miss-of : ∀ (r : Reg) (a : Expr) → hitsAny (ov (regName r)) (namesE a) ≡ False → ∀ n → n ∈N namesE a → n ∉N lcOverlaps cfg (regName r)
  miss-of r a h n i = ovOk (regName r) n (hits-miss (ov (regName r)) (namesE a) n h i)

  -- a register the address does not read, written
  pend-set : ∀ {a w x σ τ} (r : Reg) v → Pend a w x σ τ → (∀ n → n ∈N namesE a → n ∉N lcOverlaps cfg (regName r))
           → Pend a w x (S.setReg r v σ) (T.setReg r v τ)
  pend-set {a} {σ = σ} {τ} r v q h =
    pend (λ n → local r v (regs σ) (regs τ) n (p-regs q n)) (p-mem q)
         (write-ok r v (regs σ) (p-ok₁ q)) (write-ok r v (regs τ) (p-ok₂ q)) (p-nm q)
         (trans (eval-same F (T.setReg r v τ) τ (λ _ → refl) a (λ n i → frame r v (regs τ) n (h n i))) (p-at q))

  -- a store between, done in both
  pend-st : ∀ {a w x σ τ} w2 x2 v2 → Pend a w x σ τ
          → Pend a w x (st (regs σ) (storeAt cp (bits w2) x2 v2 (bytes σ))) (st (regs τ) (storeAt cp (bits w2) x2 v2 (bytes τ)))
  pend-st {a} {σ = σ} {τ} w2 x2 v2 q =
    pend (p-regs q) (λ y m → puts-top x2 v2 (bytes σ) (bytes τ) y (foot w2) (λ _ → p-mem q y m)) (p-ok₁ q) (p-ok₂ q) (p-nm q)
         (trans (NoMem.nomem F (regs τ) (storeAt cp (bits w2) x2 v2 (bytes τ)) (bytes τ) a (p-nm q)) (p-at q))

  -- the store dropped
  pend-of : ∀ {σ τ a e x v} → Sm σ τ → S.evalS σ a ≡ just x → hasMem a ≡ False
          → Pend a (widthOf e) x (st (regs σ) (storeAt cp (bits (widthOf e)) x v (bytes σ))) τ
  pend-of {σ} {τ} {a} {e} {x} {v} q ha nm =
    pend (s-regs q) (λ y m → trans (puts-miss x v (bytes σ) y (foot (widthOf e)) m) (s-mem q y)) (s-ok₁ q) (s-ok₂ q) nm
         (trans (sym (ev-same q a)) ha)

  nm-of : ∀ {a e ss} → deadStore ov a e ss ≡ True → hasMem a ≡ False
  nm-of {a} {e} {ss} d = not-T (HT.fst (&&-T {not (hasMem a)} (HT.snd (&&-T {elem sp0Name (namesE a)} d))))

  ow-of : ∀ {a e ss} → deadStore ov a e ss ≡ True → overwritten ov (namesE a) a (widthOf e) ss ≡ True
  ow-of {a} {e} {ss} d = HT.snd (&&-T {not (hasMem a)} (HT.snd (&&-T {elem sp0Name (namesE a)} d)))

  -- The store that overwrites: its address the dropped one's, its value
  -- one in both, the memories after it the same.
  record Over (a2 e2 : Expr) (x2 v2 : ℕ) (σ τ : St) : Set where
    constructor over-ok
    field
      o-nm   : hasMem a2 ≡ False
      o-a    : T.evalS τ a2 ≡ just x2
      o-e    : T.evalS τ e2 ≡ just v2
      o-mem  : ∀ y → storeAt cp (bits (widthOf e2)) x2 v2 (bytes σ) y ≡ storeAt cp (bits (widthOf e2)) x2 v2 (bytes τ) y
      o-miss : ∀ y → Miss y x2 (foot (widthOf e2)) → bytes σ y ≡ bytes τ y
  open Over

  over-at : ∀ {a w x σ τ a2 e2 x2 v2} → Pend a w x σ τ → a2 ≡ a → widthOf e2 ≡ w → x2 ≡ x → hasMem a2 ≡ False
          → T.evalS τ a2 ≡ just x2 → T.evalS τ e2 ≡ just v2 → Over a2 e2 x2 v2 σ τ
  over-at {σ = σ} {τ} {a2} {e2} {x2} {v2} q refl refl refl nm ha he =
    over-ok nm ha he (λ y → puts-top x2 v2 (bytes σ) (bytes τ) y (foot (widthOf e2)) (p-mem q y)) (p-mem q)

  over : ∀ {a w x σ τ a2 e2 x2 v2} → Pend a w x σ τ
       → (not (hasMem a2) && not (hasMem e2)) ≡ True → (eqE a2 a && eqW (widthOf e2) w) ≡ True
       → S.evalS σ a2 ≡ just x2 → S.evalS σ e2 ≡ just v2 → Over a2 e2 x2 v2 σ τ
  over {a} {w} {a2 = a2} {e2} q c1 c2 ha he =
    over-at q (eqE-sound a2 a (HT.fst (&&-T {eqE a2 a} c2)))
              (eqW-sound (widthOf e2) w (HT.snd (&&-T {eqE a2 a} c2)))
              (just-injective (trans (sym (trans (sym (evp q a2 (not-T (HT.fst (&&-T {not (hasMem a2)} c1))))) ha))
                                     (trans (cong (T.evalS _) (eqE-sound a2 a (HT.fst (&&-T {eqE a2 a} c2)))) (p-at q))))
              (not-T (HT.fst (&&-T {not (hasMem a2)} c1)))
              (trans (sym (evp q a2 (not-T (HT.fst (&&-T {not (hasMem a2)} c1))))) ha)
              (trans (sym (evp q e2 (not-T (HT.snd (&&-T {not (hasMem a2)} c1))))) he)

  -- (a store's value and address, of the output's state)
  st-ev : ∀ {a w x σ τ a2 e2 x2 v2} → Pend a w x σ τ → (not (hasMem a2) && not (hasMem e2)) ≡ True
        → S.evalS σ a2 ≡ just x2 → S.evalS σ e2 ≡ just v2 → T.evalS τ a2 ≡ just x2 × T.evalS τ e2 ≡ just v2
  st-ev {a2 = a2} {e2} q c1 ha he =
    trans (sym (evp q a2 (not-T (HT.fst (&&-T {not (hasMem a2)} c1))))) ha ,
    trans (sym (evp q e2 (not-T (HT.snd (&&-T {not (hasMem a2)} c1))))) he

  -- -------------------------------------------------------------------------
  -- The statements.

  fin1 : ∀ {τ s ss τ₁ σ′ e e′} → T.Exec1 τ s τ₁ e → Σ St (λ τ′ → T.Exec τ₁ ss τ′ e′ × Sm σ′ τ′)
       → Σ St (λ τ′ → T.Exec τ (s ∷ ss) τ′ (e ++ˡ e′) × Sm σ′ τ′)
  fin1 x₁ (τ′ , y , q′) = τ′ , T.xCons x₁ y , q′

  OwSt : Bool → Bool → Bool → Bool → Set
  OwSt c1 c2 c3 k = maybe False (λ b → b || k) (if c1 then (if c2 then HM.Just True else (if c3 then HM.Nothing else HM.Just False)) else HM.Nothing) ≡ True

  mutual
    exec-s : ∀ {σ τ ss σ′ e} → Sm σ τ → S.Exec σ ss σ′ e → Σ St (λ τ′ → T.Exec τ (memDse ov ss) τ′ e × Sm σ′ τ′)
    exec-s q S.xNil = _ , T.xNil , q
    exec-s q (S.xCons (S.xAssign h f) xs) = keep-s (stmt-same q tt (S.xAssign h f)) xs
    exec-s q (S.xCons {ss = ss} (S.xStore {a = a} {e} ha he) xs) = store-s (deadStore ov a e ss) refl q ha he xs
    exec-s q (S.xCons (S.xCall {t = t} {c} {args} {rs} ht ha d fr) xs) = keep-s (stmt-same q (world-calls SW (Call t c args rs)) (S.xCall ht ha d fr)) xs
    exec-s q (S.xCons S.xComment xs) = keep-s (stmt-same q tt S.xComment) xs
    exec-s q (S.xCons S.xIntrinsic xs) = keep-s (stmt-same q tt S.xIntrinsic) xs

    keep-s : ∀ {τ s ss σ₁ σ′ e e′} → Σ St (λ τ₁ → T.Exec1 τ s τ₁ e × Sm σ₁ τ₁) → S.Exec σ₁ ss σ′ e′
           → Σ St (λ τ′ → T.Exec τ (s ∷ memDse ov ss) τ′ (e ++ˡ e′) × Sm σ′ τ′)
    keep-s (τ₁ , x₁ , q₁) xs = fin1 x₁ (exec-s q₁ xs)

    store-s : ∀ (b : Bool) {σ τ a e x v ss σ′ e′} → deadStore ov a e ss ≡ b → Sm σ τ → S.evalS σ a ≡ just x → S.evalS σ e ≡ just v
            → S.Exec (st (regs σ) (storeAt cp (bits (widthOf e)) x v (bytes σ))) ss σ′ e′
            → Σ St (λ τ′ → T.Exec τ (if b then memDse ov ss else Store a e ∷ memDse ov ss) τ′ e′ × Sm σ′ τ′)
    store-s True  {a = a} {e} {ss = ss} d q ha he xs = exec-p {a} {widthOf e} (pend-of {e = e} q ha (nm-of {a} {e} {ss} d)) (ow-of {a} {e} {ss} d) xs
    store-s False d q ha he xs = keep-s (stmt-same q tt (S.xStore ha he)) xs

    exec-p : ∀ {a w x σ τ ss σ′ e} → Pend a w x σ τ → overwritten ov (namesE a) a w ss ≡ True → S.Exec σ ss σ′ e
           → Σ St (λ τ′ → T.Exec τ (memDse ov ss) τ′ e × Sm σ′ τ′)
    exec-p q () S.xNil
    exec-p {a} {w} q h (S.xCons {ss = ss} (S.xAssign {r = r} {e} hv f) xs) =
      asg-p (ow-asg (not (hasMem e) && not (hitsAny (ov (regName r)) (namesE a))) (overwritten ov (namesE a) a w ss) h) q hv f xs
    exec-p {a} {w} q h (S.xCons {ss = ss} (S.xStore {a = a2} {e2} ha he) xs) =
      st-p (not (hasMem a2) && not (hasMem e2)) refl (eqE a2 a && eqW (widthOf e2) w) refl (deadStore ov a2 e2 ss) refl h q ha he xs
    exec-p q () (S.xCons (S.xCall _ _ _ _) xs)
    exec-p q h (S.xCons S.xComment xs) = fin1 T.xComment (exec-p q h xs)
    exec-p q () (S.xCons S.xIntrinsic xs)

    asg-p : ∀ {a w x σ τ r e v ss σ′ e′} → (not (hasMem e) && not (hitsAny (ov (regName r)) (namesE a))) ≡ True × overwritten ov (namesE a) a w ss ≡ True
          → Pend a w x σ τ → S.evalS σ e ≡ just v → Fits r → S.Exec (S.setReg r v σ) ss σ′ e′
          → Σ St (λ τ′ → T.Exec τ (Assign r e ∷ memDse ov ss) τ′ e′ × Sm σ′ τ′)
    asg-p {a} {r = r} {e} {v} (hc , ho) q hv f xs =
      fin1 (T.xAssign (trans (sym (evp q e (not-T (HT.fst (&&-T {not (hasMem e)} hc))))) hv) f)
           (exec-p (pend-set r v q (miss-of r a (not-T (HT.snd (&&-T {not (hasMem e)} hc))))) ho xs)

    -- a store after the dropped one: the one that overwrites it, or one
    -- between, kept
    st-p : ∀ {a w x σ τ a2 e2 x2 v2 ss σ′ e′} (c1 : Bool) → (not (hasMem a2) && not (hasMem e2)) ≡ c1
         → (c2 : Bool) → (eqE a2 a && eqW (widthOf e2) w) ≡ c2 → (c3 : Bool) → deadStore ov a2 e2 ss ≡ c3
         → OwSt c1 c2 c3 (overwritten ov (namesE a) a w ss) → Pend a w x σ τ
         → S.evalS σ a2 ≡ just x2 → S.evalS σ e2 ≡ just v2
         → S.Exec (st (regs σ) (storeAt cp (bits (widthOf e2)) x2 v2 (bytes σ))) ss σ′ e′
         → Σ St (λ τ′ → T.Exec τ (if c3 then memDse ov ss else Store a2 e2 ∷ memDse ov ss) τ′ e′ × Sm σ′ τ′)
    st-p True e1 True  e2 c3 e3 h q ha he xs = over-p c3 e3 (over q e1 e2 ha he) q xs
    st-p True e1 False e2 True  e3 () q ha he xs
    st-p {a2 = a2} {ee} {x2} {v2} True e1 False e2 False e3 h q ha he xs =
      fin1 (T.xStore (proj₁ (st-ev {a2 = a2} {ee} q e1 ha he)) (proj₂ (st-ev {a2 = a2} {ee} q e1 ha he))) (exec-p (pend-st (widthOf ee) x2 v2 q) h xs)
    st-p False e1 c2 e2 c3 e3 () q ha he xs

    over-p : ∀ (b : Bool) {a w x σ τ a2 e2 x2 v2 ss σ′ e′} → deadStore ov a2 e2 ss ≡ b → Over a2 e2 x2 v2 σ τ → Pend a w x σ τ
           → S.Exec (st (regs σ) (storeAt cp (bits (widthOf e2)) x2 v2 (bytes σ))) ss σ′ e′
           → Σ St (λ τ′ → T.Exec τ (if b then memDse ov ss else Store a2 e2 ∷ memDse ov ss) τ′ e′ × Sm σ′ τ′)
    over-p True  {σ = σ} {a2 = a2} {e2} {x2} {v2} {ss} d o q xs =
      exec-p {a2} {widthOf e2} (pend (p-regs q) (λ y m → trans (puts-miss x2 v2 (bytes σ) y (foot (widthOf e2)) m) (o-miss o y m)) (p-ok₁ q) (p-ok₂ q) (o-nm o) (o-a o))
             (ow-of {a2} {e2} {ss} d) xs
    over-p False d o q xs = fin1 (T.xStore (o-a o) (o-e o)) (exec-s (same-ok (p-regs q) (o-mem o) (p-ok₁ q) (p-ok₂ q)) xs)

  -- Statements cut inside: the window has no call, so none is cut there.
  mutual
    cut-s : ∀ {σ τ ss e} → Sm σ τ → S.ExecCut σ ss e → T.ExecCut τ (memDse ov ss) e
    cut-s q (S.cHere (S.xCallCut {t = t} {c} {args} {rs} ht ha k)) = T.cHere (cut1-same q (world-calls SW (Call t c args rs)) (S.xCallCut ht ha k))
    cut-s q (S.cThere (S.xAssign h f) xs) = keep-c (stmt-same q tt (S.xAssign h f)) xs
    cut-s q (S.cThere {ss = ss} (S.xStore {a = a} {e} ha he) xs) = store-c (deadStore ov a e ss) refl q ha he xs
    cut-s q (S.cThere (S.xCall {t = t} {c} {args} {rs} ht ha d fr) xs) = keep-c (stmt-same q (world-calls SW (Call t c args rs)) (S.xCall ht ha d fr)) xs
    cut-s q (S.cThere S.xComment xs) = keep-c (stmt-same q tt S.xComment) xs
    cut-s q (S.cThere S.xIntrinsic xs) = keep-c (stmt-same q tt S.xIntrinsic) xs

    keep-c : ∀ {τ s ss σ₁ e e′} → Σ St (λ τ₁ → T.Exec1 τ s τ₁ e × Sm σ₁ τ₁) → S.ExecCut σ₁ ss e′
           → T.ExecCut τ (s ∷ memDse ov ss) (e ++ˡ e′)
    keep-c (τ₁ , x₁ , q₁) xs = T.cThere x₁ (cut-s q₁ xs)

    store-c : ∀ (b : Bool) {σ τ a e x v ss e′} → deadStore ov a e ss ≡ b → Sm σ τ → S.evalS σ a ≡ just x → S.evalS σ e ≡ just v
            → S.ExecCut (st (regs σ) (storeAt cp (bits (widthOf e)) x v (bytes σ))) ss e′
            → T.ExecCut τ (if b then memDse ov ss else Store a e ∷ memDse ov ss) e′
    store-c True  {a = a} {e} {ss = ss} d q ha he xs = cut-p {a} {widthOf e} (pend-of {e = e} q ha (nm-of {a} {e} {ss} d)) (ow-of {a} {e} {ss} d) xs
    store-c False d q ha he xs = keep-c (stmt-same q tt (S.xStore ha he)) xs

    cut-p : ∀ {a w x σ τ ss e} → Pend a w x σ τ → overwritten ov (namesE a) a w ss ≡ True → S.ExecCut σ ss e
          → T.ExecCut τ (memDse ov ss) e
    cut-p q () (S.cHere (S.xCallCut _ _ _))
    cut-p {a} {w} q h (S.cThere {ss = ss} (S.xAssign {r = r} {e} hv f) xs) =
      asg-c (ow-asg (not (hasMem e) && not (hitsAny (ov (regName r)) (namesE a))) (overwritten ov (namesE a) a w ss) h) q hv f xs
    cut-p {a} {w} q h (S.cThere {ss = ss} (S.xStore {a = a2} {e2} ha he) xs) =
      st-c (not (hasMem a2) && not (hasMem e2)) refl (eqE a2 a && eqW (widthOf e2) w) refl (deadStore ov a2 e2 ss) refl h q ha he xs
    cut-p q () (S.cThere (S.xCall _ _ _ _) xs)
    cut-p q h (S.cThere S.xComment xs) = T.cThere T.xComment (cut-p q h xs)
    cut-p q () (S.cThere S.xIntrinsic xs)

    asg-c : ∀ {a w x σ τ r e v ss e′} → (not (hasMem e) && not (hitsAny (ov (regName r)) (namesE a))) ≡ True × overwritten ov (namesE a) a w ss ≡ True
          → Pend a w x σ τ → S.evalS σ e ≡ just v → Fits r → S.ExecCut (S.setReg r v σ) ss e′
          → T.ExecCut τ (Assign r e ∷ memDse ov ss) e′
    asg-c {a} {r = r} {e} {v} (hc , ho) q hv f xs =
      T.cThere (T.xAssign (trans (sym (evp q e (not-T (HT.fst (&&-T {not (hasMem e)} hc))))) hv) f)
               (cut-p (pend-set r v q (miss-of r a (not-T (HT.snd (&&-T {not (hasMem e)} hc))))) ho xs)

    st-c : ∀ {a w x σ τ a2 e2 x2 v2 ss e′} (c1 : Bool) → (not (hasMem a2) && not (hasMem e2)) ≡ c1
         → (c2 : Bool) → (eqE a2 a && eqW (widthOf e2) w) ≡ c2 → (c3 : Bool) → deadStore ov a2 e2 ss ≡ c3
         → OwSt c1 c2 c3 (overwritten ov (namesE a) a w ss) → Pend a w x σ τ
         → S.evalS σ a2 ≡ just x2 → S.evalS σ e2 ≡ just v2
         → S.ExecCut (st (regs σ) (storeAt cp (bits (widthOf e2)) x2 v2 (bytes σ))) ss e′
         → T.ExecCut τ (if c3 then memDse ov ss else Store a2 e2 ∷ memDse ov ss) e′
    st-c True e1 True  e2 c3 e3 h q ha he xs = over-c c3 e3 (over q e1 e2 ha he) q xs
    st-c True e1 False e2 True  e3 () q ha he xs
    st-c {a2 = a2} {ee} {x2} {v2} True e1 False e2 False e3 h q ha he xs =
      T.cThere (T.xStore (proj₁ (st-ev {a2 = a2} {ee} q e1 ha he)) (proj₂ (st-ev {a2 = a2} {ee} q e1 ha he))) (cut-p (pend-st (widthOf ee) x2 v2 q) h xs)
    st-c False e1 c2 e2 c3 e3 () q ha he xs

    over-c : ∀ (b : Bool) {a w x σ τ a2 e2 x2 v2 ss e′} → deadStore ov a2 e2 ss ≡ b → Over a2 e2 x2 v2 σ τ → Pend a w x σ τ
           → S.ExecCut (st (regs σ) (storeAt cp (bits (widthOf e2)) x2 v2 (bytes σ))) ss e′
           → T.ExecCut τ (if b then memDse ov ss else Store a2 e2 ∷ memDse ov ss) e′
    over-c True  {σ = σ} {a2 = a2} {e2} {x2} {v2} {ss} d o q xs =
      cut-p {a2} {widthOf e2} (pend (p-regs q) (λ y m → trans (puts-miss x2 v2 (bytes σ) y (foot (widthOf e2)) m) (o-miss o y m)) (p-ok₁ q) (p-ok₂ q) (o-nm o) (o-a o))
            (ow-of {a2} {e2} {ss} d) xs
    over-c False d o q xs = T.cThere (T.xStore (o-a o) (o-e o)) (cut-s (same-ok (p-regs q) (o-mem o) (p-ok₁ q) (p-ok₂ q)) xs)

  -- -------------------------------------------------------------------------
  -- The blocks.

  module Blocks (bs : List Block) where
    th-to : ∀ {a τ e fin} → Σ Final (λ f → TG.Runs (memDseB ov bs) a τ e f × FinSm fin f)
          → Σ Final (λ f → TG.Then (memDseB ov bs) (goTo a) τ e f × FinSm fin f)
    th-to (f , r , w) = f , TG.tTo r , w

    stop-fin : ∀ {a b τ σ′ e} → lookupM a (byAddr bs) ≡ HM.Just b → Σ St (λ τ′ → T.Exec τ (memDse ov (bStmts b)) τ′ e × Sm σ′ τ′)
             → Σ Final (λ f → TG.Runs (memDseB ov bs) a τ e f × FinSm fCut f)
    stop-fin {a} {b} {τ} {e = e} lk (τ′ , x , _) =
      fCut , TG.rStop (at-just ov bs a lk) (subst (λ l → T.Exec τ l τ′ e) (sym (mem-eq ov (bStmts b))) x) , fsCut

    blk-fin : ∀ {a b τ τ′ e e′ nx fin} → lookupM a (byAddr bs) ≡ HM.Just b → T.Exec τ (memDse ov (bStmts b)) τ′ e → TG.Go τ′ (bTerm b) nx
            → Σ Final (λ f → TG.Then (memDseB ov bs) nx τ′ e′ f × FinSm fin f)
            → Σ Final (λ f → TG.Runs (memDseB ov bs) a τ (e ++ˡ e′) f × FinSm fin f)
    blk-fin {a} {b} {τ} {τ′} {e} lk x g (f , th , w) =
      f , TG.rBlock (at-just ov bs a lk) (subst (λ l → T.Exec τ l τ′ e) (sym (mem-eq ov (bStmts b))) x) g th , w

    mutual
      runs-m : ∀ {a σ τ e fin} → Sm σ τ → SG.Runs bs a σ e fin → Σ Final (λ f → TG.Runs (memDseB ov bs) a τ e f × FinSm fin f)
      runs-m q SG.rCut = fCut , TG.rCut , fsCut
      runs-m q (SG.rOut {a = a} lk) = _ , TG.rOut (at-none ov bs a lk) , fsOut q
      runs-m q (SG.rStop lk x) = stop-fin lk (exec-s q x)
      runs-m {τ = τ} q (SG.rStopIn {a = a} {b = b} {e = e} lk x) =
        fCut , TG.rStopIn (at-just ov bs a lk) (subst (λ l → T.ExecCut τ l e) (sym (mem-eq ov (bStmts b))) (cut-s q x)) , fsCut
      runs-m q (SG.rBlock lk x g th) = block-m lk g th (exec-s q x)

      block-m : ∀ {a b τ σ′ e e′ nx fin} → lookupM a (byAddr bs) ≡ HM.Just b → SG.Go σ′ (bTerm b) nx → SG.Then bs nx σ′ e′ fin
              → Σ St (λ τ′ → T.Exec τ (memDse ov (bStmts b)) τ′ e × Sm σ′ τ′)
              → Σ Final (λ f → TG.Runs (memDseB ov bs) a τ (e ++ˡ e′) f × FinSm fin f)
      block-m lk g th (τ′ , x , q′) = blk-fin lk x (go-same q′ g) (then-m q′ th)

      then-m : ∀ {nx σ τ e fin} → Sm σ τ → SG.Then bs nx σ e fin → Σ Final (λ f → TG.Then (memDseB ov bs) nx τ e f × FinSm fin f)
      then-m q (SG.tTo r) = th-to (runs-m q r)
      then-m q SG.tRet    = _ , TG.tRet , fsRet q
      then-m q SG.tEnd    = _ , TG.tEnd , fsEnd q

-- ---------------------------------------------------------------------------
-- The whole program: the step of each function keeps its meaning.

module MemLink (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp)
               (progP progQ : List Func)
               (spMach : regName (pSp P) ∈N lcAll cfg)
               (spNV : pVirtual P (regName (pSp P)) ≡ False)
               (ov : String → List String) (ovOk : ∀ x n → n ∉N ov x → n ∉N lcOverlaps cfg x) where
  open SameLink cfg F RFof P E progP progQ spMach spNV using (module PP; module PQ; FunSim; FinR; CallsSim; CallsCut; module Crossing; module OneWorld)

  memF : Func → Func
  memF f = MkFunc (fEntry f) (memDseB ov (fBlocks f)) (fRets f)

  mem-fin : ∀ tv f n (cs : CallsSim n tv) (cc : CallsCut n tv) {τ e fin}
          → Σ Final (λ f′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) (memDseB ov (fBlocks f)) (fEntry f) τ e f′
                          × SameW.FinSm cfg F (RFof tv) (PP.callsAt n tv) (PQ.callsAt n tv) fin f′)
          → Σ Final (λ f′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) (memDseB ov (fBlocks f)) (fEntry f) τ e f′ × FinR tv (fRets f) fin f′)
  mem-fin tv f n cs cc (f′ , r , w) = f′ , r , OneWorld.fin-r n tv cs cc w

  mem-fun : ∀ tv f → FunSim tv f (memF f)
  mem-fun tv f n cs cc ((hr , hm) , o₁ , o₂ , _) r =
    mem-fin tv f n cs cc
      (MemSound.Blocks.runs-m cfg F (RFof tv) (PP.callsAt n tv) (PQ.callsAt n tv) (Crossing.same-world n tv cs cc) ov ovOk (fBlocks f)
                              (SameW.same-ok hr hm o₁ o₂) r)
