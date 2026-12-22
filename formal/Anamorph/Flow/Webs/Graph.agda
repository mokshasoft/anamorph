-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Flow.Webs's renaming refines what a function means (plan 0.16, section
-- 3): where webs gives blocks (its check passed), a run of the input from
-- the entry, and the run of the output from the same state, make the same
-- calls in the same order and end alike (WMatch: at a return the same
-- values returned and memory alike; at an end, and past the function, the
-- machine's registers at their widths and memory alike). The table of what
-- each block starts from need not be a fixpoint of anything: the check
-- says that what holds at every block's end holds of what each successor
-- starts from.
module Anamorph.Flow.Webs.Graph where

open import Haskell.Prelude using (Bool; True; False; String; Integer; fst; snd; _&&_; _||_; not; _==_; elem; all)
open import Haskell.Prim.Integer using (iNumberInteger)
open import Agda.Builtin.FromNat using (Number; fromNat)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Prim using (magic)
open import Haskell.Data.Maybe using (fromMaybe)
open import Agda.Builtin.Unit using (⊤; tt)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_) renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt hiding (module Reads)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.Simplify.Typing using (eqW-sound)
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Live using (LiveCfg; byAddr)
open import Anamorph.Flow.Live.Dse using (map-map)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval using (SameMem)
open import Anamorph.Flow.Sem.Graph using (Next; goTo; goRet; goEnd; Final; fRet; fEnd; fOut; fCut; module Graph)
open import Anamorph.Flow.Sem.Res using (module RunR)
open import Anamorph.Flow.Sem.Bridge using (module Bridge; AllSelf)
open import Anamorph.Flow.Prop.GraphSim using (go-succ)
open import Anamorph.Flow.Prop.Seeds using (lookup-key; pairs-keyed; lookup-at; pair-inj)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws using (bool; if-T; if-F; eqS; eqS-refl; &&-T; T≢F)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there; keyed; lookup-keyed; lookup-keyed-just; fmapM)
open import Anamorph.Flow.Webs
open import Anamorph.Flow.Webs.Facts
open import Anamorph.Flow.Webs.Sim

-- ---------------------------------------------------------------------------
-- Lists

elem-++ : ∀ (x : String) (l₁ l₂ : List String) → elem x (l₁ HP.++ l₂) ≡ False → elem x l₁ ≡ False × elem x l₂ ≡ False
elem-++ x []       l₂ h = refl , h
elem-++ x (y ∷ l₁) l₂ h =
  cong₂ _||_ (HT.fst (or-F {x == y} h)) (proj₁ (elem-++ x l₁ l₂ (HT.snd (or-F {x == y} h)))) , proj₂ (elem-++ x l₁ l₂ (HT.snd (or-F {x == y} h)))

all-elem-by : ∀ (p : String → Bool) (x y : String) (l : List String) → (p y && all p l) ≡ True → ((x == y) || elem x l) ≡ True
            → (x == y) ≡ True ⊎ (x == y) ≡ False → (all p l ≡ True → elem x l ≡ True → p x ≡ True) → p x ≡ True
all-elem-by p x y l a e (inj₁ xy) ih = trans (cong p (eqS x y xy)) (HT.fst (&&-T a))
all-elem-by p x y l a e (inj₂ xy) ih = ih (HT.snd (&&-T {p y} a)) (trans (sym (cong (λ z → z || elem x l) xy)) e)

all-elem : ∀ (p : String → Bool) (x : String) (l : List String) → all p l ≡ True → elem x l ≡ True → p x ≡ True
all-elem p x []      a ()
all-elem p x (y ∷ l) a e = all-elem-by p x y l a e (bool (x == y)) (all-elem p x l)

-- ---------------------------------------------------------------------------
-- Where paths meet

imp-by : ∀ (m₁ m₂ : Facts) (x : String) → impM m₁ m₂ ≡ True
       → (b : Bool) → elem x (keysNM m₁ HP.++ keysNM m₂) ≡ b → impF (factOf m₁ x) (factOf m₂ x) ≡ True
imp-by m₁ m₂ x h True  e = all-elem (λ k → impF (factOf m₁ k) (factOf m₂ k)) x (keysNM m₁ HP.++ keysNM m₂) h e
imp-by m₁ m₂ x h False e =
  trans (cong₂ impF (nokey x m₁ (proj₁ (elem-++ x (keysNM m₁) (keysNM m₂) e))) (nokey x m₂ (proj₂ (elem-++ x (keysNM m₁) (keysNM m₂) e))))
        (eqS-refl x)

imp-all : ∀ (m₁ m₂ : Facts) → impM m₁ m₂ ≡ True → ∀ x → impF (factOf m₁ x) (factOf m₂ x) ≡ True
imp-all m₁ m₂ h x = imp-by m₁ m₂ x h (elem x (keysNM m₁ HP.++ keysNM m₂)) refl

hold-imp : ∀ {σ τ} (x : String) (f g : Fact) → impF f g ≡ True → Holds x f σ τ → Holds x g σ τ
hold-imp x f          Gone       i h = tt
hold-imp {σ} {τ} x (Full n)   (Full k)   i h = trans (cong (regs τ) (sym (eqS n k i))) h
hold-imp {σ} {τ} x (Full n)   (Part k w) i h = cong (mod2 (bits w)) (trans (cong (regs τ) (sym (eqS n k i))) h)
hold-imp {σ} {τ} x (Part n w) (Part k v) i h =
  subst (λ u → mod2 (bits u) (regs τ k) ≡ mod2 (bits u) (regs σ x)) (eqW-sound w v (HT.snd (&&-T {n == k} i)))
        (trans (cong (λ z → mod2 (bits w) (regs τ z)) (sym (eqS n k (HT.fst (&&-T {n == k} i))))) h)
hold-imp x (Part n w) (Full k)   () h
hold-imp x Gone       (Full k)   () h
hold-imp x Gone       (Part k w) () h

-- What ends alike.
module WebsGraph (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (Wd : World) (wc : WebCfg) where
  open RegFile RF
  open RunR cfg F RF Wd
  open WebsSim cfg F RF Wd wc

  data WMatch : Final → Final → Set where
    wRet : ∀ {xs ys σ τ} → HP.map argReg ys ≡ HP.map argReg xs → evalAll σ (HP.map argVal xs) ≡ evalAll τ (HP.map argVal ys)
         → SameMem σ τ → WMatch (fRet xs σ) (fRet ys τ)
    wEnd : ∀ {σ τ} → SameMem σ τ → AtW (wcRegs wc) σ τ → WMatch (fEnd σ) (fEnd τ)
    wOut : ∀ {a σ τ} → SameMem σ τ → AtW (wcRegs wc) σ τ → WMatch (fOut a σ) (fOut a τ)
    wCut : WMatch fCut fCut

  wr-imp : ∀ {σ τ} (m₁ m₂ : Facts) → impM m₁ m₂ ≡ True → WR m₁ σ τ → WR m₂ σ τ
  wr-imp m₁ m₂ i R = record
    { r-mem  = r-mem R
    ; r-ok₁  = r-ok₁ R
    ; r-ok₂  = r-ok₂ R
    ; r-fact = λ x → hold-imp x (factOf m₁ x) (factOf m₂ x) (imp-all m₁ m₂ i x) (r-fact R x) }

  regs-renArg : ∀ (m : Facts) (xs : List Arg) → HP.map argReg (HP.map (renArg m) xs) ≡ HP.map argReg xs
  regs-renArg m []       = refl
  regs-renArg m (x ∷ xs) = cong (argReg x ∷_) (regs-renArg m xs)

  -- -------------------------------------------------------------------------
  -- A block's end

  ⊎-F : ∀ {a b : Bool} → (a && b) ≡ True → b ≡ True
  ⊎-F h = HT.snd (&&-T h)

  -- Where the ends go, alike: a return of the values renamed, read by what
  -- is known at the end; an end with the registers themselves.
  data NM (m : Facts) : Next → Next → Set where
    nTo  : ∀ {a} → NM m (goTo a) (goTo a)
    nRet : ∀ {xs} → okArgs m xs ≡ True → NM m (goRet xs) (goRet (HP.map (renArg m) xs))
    nEnd : sees m (wcRegs wc) ≡ True → NM m goEnd goEnd

  module Ends (WW : WebWorld) where
    open Steps WW

    go-sim : ∀ {m σ τ nx} (t : Term) → WR m σ τ → okT wc m t ≡ True → Go σ t nx
           → Σ Next (λ nx′ → Go τ (renT m t) nx′ × NM m nx nx′)
    go-sim (TRet xs)     R ok gRet  = goRet (HP.map (renArg _) xs) , gRet , nRet ok
    go-sim TEnd          R ok gEnd  = goEnd , gEnd , nEnd ok
    go-sim (TFall n)     R ok gFall = goTo n , gFall , nTo
    go-sim (TGoto g)     R ok gGoto = goTo g , gGoto , nTo
    go-sim {m} (TIf c g n) R ok (gIfT h) = goTo g , gIfT (trans (sym (Ev.ev R c ok)) h) , nTo
    go-sim {m} (TIf c g n) R ok (gIfF h) = goTo n , gIfF (trans (sym (Ev.ev R c ok)) h) , nTo
    go-sim {m} (TSwitch e ts) R ok (gSw h i) = _ , gSw (trans (sym (Ev.ev R e ok)) h) i , nTo

    -- -----------------------------------------------------------------------
    -- The runs of the blocks

    module WRuns (bs : List Block) (tbl : Table) (ok : checked wc bs tbl ≡ True) (ty : ∀ b → In b bs → AllTyped (bStmts b)) where

      bs′ : List Block
      bs′ = HP.map (renB wc tbl) bs

      by-eq : byAddr bs′ ≡ keyed bStart (renB wc tbl) bs
      by-eq = cong fromListM (map-map (λ b → (bStart b HT., b)) (renB wc tbl) bs)

      look-just : ∀ {a b} → lookupM a (byAddr bs) ≡ HM.Just b → lookupM a (byAddr bs′) ≡ HM.Just (renB wc tbl b)
      look-just {a} {b} lk = trans (cong (lookupM a) by-eq) (lookup-keyed-just bStart (renB wc tbl) a bs b lk)

      look-none : ∀ {a} → lookupM a (byAddr bs) ≡ HM.Nothing → lookupM a (byAddr bs′) ≡ HM.Nothing
      look-none {a} lk = trans (cong (lookupM a) by-eq) (trans (lookup-keyed bStart (renB wc tbl) a bs) (cong (fmapM (renB wc tbl)) lk))

      found-at : ∀ {a b} → lookupM a (byAddr bs) ≡ HM.Just b → bStart b ≡ a
      found-at {a} {b} lk = lookup-key bStart bs a b lk

      bi-by : ∀ {a b} → Σ Block (λ y → In y bs × (a HT., b) ≡ (bStart y HT., y)) → In b bs
      bi-by (y , t , e) = subst (λ z → In z bs) (sym (proj₂ (pair-inj e))) t

      blk-in : ∀ {a b} → lookupM a (byAddr bs) ≡ HM.Just b → In b bs
      blk-in {a} {b} lk = bi-by (pairs-keyed bStart bs (a HT., b) (lookup-at a (keyed bStart (λ x → x) bs) b lk))

      blocks-in : ∀ (xs : List Block) → blocksOK wc bs tbl xs ≡ True → ∀ b → In b xs → blockAt wc bs tbl b (lookupT tbl (bStart b)) ≡ True
      blocks-in (b ∷ xs) h .b in-here    = HT.fst (&&-T h)
      blocks-in (x ∷ xs) h b (in-there i) = blocks-in xs (HT.snd (&&-T {blockAt wc bs tbl x (lookupT tbl (bStart x))} h)) b i

      blk-ok : ∀ {a b m} → lookupM a (byAddr bs) ≡ HM.Just b → lookupT tbl (bStart b) ≡ HM.Just m → blockAt wc bs tbl b (HM.Just m) ≡ True
      blk-ok {a} {b} lk lt = subst (λ z → blockAt wc bs tbl b z ≡ True) lt (blocks-in bs (HT.snd (&&-T ok)) b (blk-in lk))

      stmts-eq : ∀ {b m} → lookupT tbl (bStart b) ≡ HM.Just m → bStmts (renB wc tbl b) ≡ walkR wc (bStart b) 0 m (bStmts b)
      stmts-eq {b} lt = cong (λ z → walkR wc (bStart b) 0 (fromMaybe emptyNM z) (bStmts b)) lt

      term-eq : ∀ {b m} → lookupT tbl (bStart b) ≡ HM.Just m → bTerm (renB wc tbl b) ≡ renT (endFacts wc m b) (bTerm b)
      term-eq {b} lt = cong (λ z → renT (endFacts wc (fromMaybe emptyNM z) b) (bTerm b)) lt

      -- What holds at the start of the run from an address.
      WInv : Integer → St → St → Set
      WInv a σ τ = (lookupM a (byAddr bs) ≡ HM.Nothing → SameMem σ τ × AtW (wcRegs wc) σ τ)
                × (∀ {b} → lookupM a (byAddr bs) ≡ HM.Just b → Σ Facts (λ m → lookupT tbl a ≡ HM.Just m × WR m σ τ))

      si-by : ∀ {mE σ τ} (s : Integer) → WR mE σ τ → (r : HM.Maybe Facts) → lookupT tbl s ≡ r → succIn mE r ≡ True
            → Σ Facts (λ m → lookupT tbl s ≡ HM.Just m × WR m σ τ)
      si-by s R HM.Nothing  e ()
      si-by {mE} s R (HM.Just ms) e h = ms , e , wr-imp mE ms h R

      succs-in : ∀ {mE} (l : List Integer) → succsOK wc bs tbl mE l ≡ True → ∀ s → In s l → succAt wc tbl mE s (lookupM s (byAddr bs)) ≡ True
      succs-in (x ∷ l) h .x in-here     = HT.fst (&&-T h)
      succs-in {mE} (x ∷ l) h s (in-there i) = succs-in l (HT.snd (&&-T {succAt wc tbl mE x (lookupM x (byAddr bs))} h)) s i

      succ-inv : ∀ {mE σ τ} (s : Integer) → WR mE σ τ → succAt wc tbl mE s (lookupM s (byAddr bs)) ≡ True → WInv s σ τ
      succ-inv {mE} s R h =
        (λ lk → r-mem R , sees-at (wcRegs wc) R (subst (λ z → succAt wc tbl mE s z ≡ True) lk h)) ,
        (λ {b} lk → si-by s R (lookupT tbl s) refl (subst (λ z → succAt wc tbl mE s z ≡ True) lk h))

      th-to : ∀ {a τ e fin} → Σ Final (λ f → Runs bs′ a τ e f × WMatch fin f) → Σ Final (λ f → Then bs′ (goTo a) τ e f × WMatch fin f)
      th-to (f , r , w) = f , tTo r , w

      blk-stop : ∀ {a b τ σ′ e m} → lookupM a (byAddr bs) ≡ HM.Just b → lookupT tbl (bStart b) ≡ HM.Just m
               → Σ St (λ τ′ → Exec τ (walkR wc (bStart b) 0 m (bStmts b)) τ′ e × WR (walkF wc (bStart b) 0 m (bStmts b)) σ′ τ′)
               → Σ Final (λ f → Runs bs′ a τ e f × WMatch fCut f)
      blk-stop {b = b} {τ} {e = e} lk lt (τ′ , x , R′) = fCut , rStop (look-just lk) (subst (λ z → Exec τ z τ′ e) (sym (stmts-eq {b} lt)) x) , wCut

      blk-fin : ∀ {a b τ τ′ e e′ nx′ fin m} → lookupM a (byAddr bs) ≡ HM.Just b → lookupT tbl (bStart b) ≡ HM.Just m
              → Exec τ (walkR wc (bStart b) 0 m (bStmts b)) τ′ e → Go τ′ (renT (endFacts wc m b) (bTerm b)) nx′
              → Σ Final (λ f → Then bs′ nx′ τ′ e′ f × WMatch fin f)
              → Σ Final (λ f → Runs bs′ a τ (e ++ˡ e′) f × WMatch fin f)
      blk-fin {b = b} {τ} {τ′} {e} {nx′ = nx′} lk lt x g (f , th , w) =
        f , rBlock (look-just lk) (subst (λ z → Exec τ z τ′ e) (sym (stmts-eq {b} lt)) x) (subst (λ z → Go τ′ z nx′) (sym (term-eq {b} lt)) g) th , w

      mutual
        wruns : ∀ {a σ τ e fin} → WInv a σ τ → Runs bs a σ e fin → Σ Final (λ f → Runs bs′ a τ e f × WMatch fin f)
        wruns I rCut      = fCut , rCut , wCut
        wruns I (rOut lk) = fOut _ _ , rOut (look-none lk) , wOut (proj₁ (proj₁ I lk)) (proj₂ (proj₁ I lk))
        wruns I (rStop {b = b} lk x) = stop-at lk (proj₂ I lk) x
        wruns I (rStopIn {b = b} lk c) = cut-at lk (proj₂ I lk) c
        wruns I (rBlock {b = b} lk x g th) = run-at lk (proj₂ I lk) x g th

        cut-at : ∀ {a b σ τ e} → lookupM a (byAddr bs) ≡ HM.Just b → Σ Facts (λ m → lookupT tbl a ≡ HM.Just m × WR m σ τ)
               → ExecCut σ (bStmts b) e → Σ Final (λ f → Runs bs′ a τ e f × WMatch fCut f)
        cut-at {a} {b} {τ = τ} {e} lk (m , lt , R) c =
          fCut ,
          rStopIn (look-just lk)
            (subst (λ z → ExecCut τ z e) (sym (stmts-eq {b} (trans (cong (lookupT tbl) (found-at lk)) lt)))
              (walk-cut (bStart b) (bStmts b) 0 R
                (HT.fst (&&-T {walkOk wc (bStart b) 0 m (bStmts b)} (blk-ok lk (trans (cong (lookupT tbl) (found-at lk)) lt)))) (ty b (blk-in lk)) c)) ,
          wCut

        stop-at : ∀ {a b σ τ σ′ e} → lookupM a (byAddr bs) ≡ HM.Just b → Σ Facts (λ m → lookupT tbl a ≡ HM.Just m × WR m σ τ)
                → Exec σ (bStmts b) σ′ e → Σ Final (λ f → Runs bs′ a τ e f × WMatch fCut f)
        stop-at {a} {b} {σ′ = σ′} lk (m , lt , R) x =
          blk-stop {b = b} {σ′ = σ′} lk (trans (cong (lookupT tbl) (found-at lk)) lt)
            (walk-sim (bStart b) (bStmts b) 0 R
              (HT.fst (&&-T {walkOk wc (bStart b) 0 m (bStmts b)} (blk-ok lk (trans (cong (lookupT tbl) (found-at lk)) lt)))) (ty b (blk-in lk)) x)

        run-at : ∀ {a b σ τ σ′ e e′ nx fin} → lookupM a (byAddr bs) ≡ HM.Just b → Σ Facts (λ m → lookupT tbl a ≡ HM.Just m × WR m σ τ)
               → Exec σ (bStmts b) σ′ e → Go σ′ (bTerm b) nx → Then bs nx σ′ e′ fin
               → Σ Final (λ f → Runs bs′ a τ (e ++ˡ e′) f × WMatch fin f)
        run-at {a} {b} lk (m , lt , R) x g th =
          run-walk {b = b} lk (trans (cong (lookupT tbl) (found-at lk)) lt) g th
            (walk-sim (bStart b) (bStmts b) 0 R
              (HT.fst (&&-T {walkOk wc (bStart b) 0 m (bStmts b)} (blk-ok lk (trans (cong (lookupT tbl) (found-at lk)) lt)))) (ty b (blk-in lk)) x)

        run-walk : ∀ {a b τ σ′ e e′ nx fin m} → lookupM a (byAddr bs) ≡ HM.Just b → lookupT tbl (bStart b) ≡ HM.Just m
                 → Go σ′ (bTerm b) nx → Then bs nx σ′ e′ fin
                 → Σ St (λ τ′ → Exec τ (walkR wc (bStart b) 0 m (bStmts b)) τ′ e × WR (walkF wc (bStart b) 0 m (bStmts b)) σ′ τ′)
                 → Σ Final (λ f → Runs bs′ a τ (e ++ˡ e′) f × WMatch fin f)
        run-walk {b = b} {m = m} lk lt g th (τ′ , x , R′) =
          run-end {b = b} lk lt x g th R′
            (go-sim (bTerm b) R′ (HT.fst (&&-T {okT wc (endFacts wc m b) (bTerm b)} (HT.snd (&&-T {walkOk wc (bStart b) 0 m (bStmts b)} (blk-ok lk lt))))) g)

        run-end : ∀ {a b τ τ′ σ′ e e′ nx fin m} → lookupM a (byAddr bs) ≡ HM.Just b → lookupT tbl (bStart b) ≡ HM.Just m
                → Exec τ (walkR wc (bStart b) 0 m (bStmts b)) τ′ e → Go σ′ (bTerm b) nx → Then bs nx σ′ e′ fin
                → WR (endFacts wc m b) σ′ τ′
                → Σ Next (λ nx′ → Go τ′ (renT (endFacts wc m b) (bTerm b)) nx′ × NM (endFacts wc m b) nx nx′)
                → Σ Final (λ f → Runs bs′ a τ (e ++ˡ e′) f × WMatch fin f)
        run-end {b = b} {m = m} lk lt x g th R′ (nx′ , g′ , nm) =
          blk-fin {b = b} lk lt x g′
            (wthen (bTerm b) nm R′
              (HT.snd (&&-T {okT wc (endFacts wc m b) (bTerm b)} (HT.snd (&&-T {walkOk wc (bStart b) 0 m (bStmts b)} (blk-ok lk lt)))))
              g th)

        wthen : ∀ {mE σ τ nx nx′ e fin} (t : Term) → NM mE nx nx′ → WR mE σ τ → succsOK wc bs tbl mE (succsOf t) ≡ True
              → Go σ t nx → Then bs nx σ e fin → Σ Final (λ f → Then bs′ nx′ τ e f × WMatch fin f)
        wthen t (nTo {a}) R sk g (tTo r) = th-to (wruns (succ-inv a R (succs-in (succsOf t) sk a (go-succ t g))) r)
        wthen {mE} t (nRet {xs} okr) R sk g tRet = _ , tRet , wRet (regs-renArg mE xs) (args-ev R xs okr) (r-mem R)
        wthen t (nEnd s) R sk g tEnd = _ , tEnd , wEnd (r-mem R) (sees-at (wcRegs wc) R s)

      -- From the entry, both from the same state.
      entry-wr : ∀ {σ τ} → SameMem σ τ → (∀ n → regs τ n ≡ regs σ n) → Ok (regs σ) → Ok (regs τ) → WR emptyNM σ τ
      entry-wr sm eq o₁ o₂ = record { r-mem = sm ; r-ok₁ = o₁ ; r-ok₂ = o₂ ; r-fact = eq }

      entry-inv : ∀ {σ τ} → WR emptyNM σ τ → (∀ n → regs τ n ≡ regs σ n) → WInv (wcEntry wc) σ τ
      entry-inv R eq =
        (λ lk → r-mem R , λ r i → cong (mod2 (bits (regW r))) (sym (eq (regName r)))) ,
        (λ {b} lk → si-by (wcEntry wc) R (lookupT tbl (wcEntry wc)) refl
                      (subst (λ z → entryAt tbl (wcEntry wc) z ≡ True) lk (HT.fst (&&-T ok))))

      webs-runs : ∀ {σ τ e fin} → SameMem σ τ → (∀ n → regs τ n ≡ regs σ n) → Ok (regs σ) → Ok (regs τ)
                → Runs bs (wcEntry wc) σ e fin → Σ Final (λ f → Runs bs′ (wcEntry wc) τ e f × WMatch fin f)
      webs-runs sm eq o₁ o₂ r = wruns (entry-inv (entry-wr sm eq o₁ o₂) eq) r

  -- -------------------------------------------------------------------------
  -- The pass

  ww-by : ∀ (bs : List Block) (t : Table) {out : List Block} (b : Bool) → checked wc bs t ≡ b
        → (HP.if b then HM.Just (HP.map (renB wc t) bs) else HM.Nothing) ≡ HM.Just out
        → checked wc bs t ≡ True × HP.map (renB wc t) bs ≡ out
  ww-by bs t True  c refl = c , refl
  ww-by bs t False c ()

  -- Where webs gives blocks, they refine the input's, from its entry.
  webs-ok : WebWorld → ∀ (bs out : List Block) → (∀ b → In b bs → AllTyped (bStmts b)) → webs wc bs ≡ HM.Just out
          → ∀ {σ τ e fin} → SameMem σ τ → (∀ n → regs τ n ≡ regs σ n) → Ok (regs σ) → Ok (regs τ)
          → Runs bs (wcEntry wc) σ e fin → Σ Final (λ f → Runs out (wcEntry wc) τ e f × WMatch fin f)
  webs-ok WW bs out ty h sm eq o₁ o₂ r =
    subst (λ z → Σ Final (λ f → Runs z (wcEntry wc) _ _ f × WMatch _ f))
          (proj₂ (ww-by bs (tableOf wc bs) (checked wc bs (tableOf wc bs)) refl h))
          (Ends.WRuns.webs-runs WW bs (tableOf wc bs) (proj₁ (ww-by bs (tableOf wc bs) (checked wc bs (tableOf wc bs)) refl h)) ty sm eq o₁ o₂ r)

  webs-by : WebWorld → ∀ {FS : Final → Final → Set} (bs out : List Block) → (∀ b → In b bs → AllTyped (bStmts b)) → webs wc bs ≡ HM.Just out → ∀ {σ e fin} → Ok (regs σ)
          → Σ Final (λ f₁ → Runs bs (wcEntry wc) σ e f₁ × FS fin f₁)
          → Σ Final (λ f₁ → FS fin f₁ × Σ Final (λ f₂ → Runs out (wcEntry wc) σ e f₂ × WMatch f₁ f₂))
  webs-by WW bs out ty h ok (f₁ , r₁ , q) = f₁ , q , webs-ok WW bs out ty h (λ _ → refl) (λ _ → refl) ok ok r₁

-- From Flow.Sem's meaning in the input's world, which every pass before is
-- proved in: where every result of the input gives a register to itself, a
-- run of the input from the entry is, from the same state, a run of the
-- output in Flow.Sem.Res's, in the output's world, the same calls in the
-- same order, ending alike (the worlds agree on a call from the same
-- state: Bridge.CallExt; the output's respects the convention: WebWorld).
module WebsEntry (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (Wd Wd′ : World) (wc : WebCfg) where
  open RegFile RF
  open WebsSim cfg F RF Wd′ wc using (WebWorld; AllTyped)
  open WebsGraph cfg F RF Wd′ wc using (WMatch; webs-by)

  webs-entry : WebWorld → Bridge.CallExt cfg F RF Wd Wd′ → ∀ (bs out : List Block) → (∀ b → In b bs → AllTyped (bStmts b)) → AllSelf bs
             → webs wc bs ≡ HM.Just out → ∀ {σ e fin} → Ok (regs σ) → Graph.Runs cfg F RF Wd bs (wcEntry wc) σ e fin
             → Σ Final (λ f₁ → Bridge.FinSame cfg F RF Wd Wd′ fin f₁ × Σ Final (λ f₂ → RunR.Runs cfg F RF Wd′ out (wcEntry wc) σ e f₂ × WMatch f₁ f₂))
  webs-entry WW CE bs out ty sr h ok r = webs-by WW {Bridge.FinSame cfg F RF Wd Wd′} bs out ty h ok (Bridge.bridge cfg F RF Wd Wd′ CE bs sr ok r)
