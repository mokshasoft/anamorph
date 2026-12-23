------------------------------------------------------------------------
-- What the width check gives (plan 0.16, item 6, step 4): where the
-- registers of a function's code have one width per name
-- (Flow.Model.widthTable), the table gives each its width; with the
-- machine's registers at the model's (machAt), every register of the
-- code fits the function's register file (Model.RegFile's ModelRF, its
-- names' widths the table's).
------------------------------------------------------------------------

module Anamorph.Flow.Model.Widths where

open import Haskell.Prelude hiding (Eq; _,_; _×_; _,_,_; _×_×_; ⊥; Maybe; Just; Nothing; maybe)
open import Haskell.Prelude as HP using (Maybe; Just; Nothing; maybe)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ)
open import Haskell.Data.Maybe using (isJust)
open import Data.Maybe.Base as DM using () renaming (just to djust; nothing to dnothing)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; subst; subst₂)
open import Anamorph.IR.Expr
open import Anamorph.IR.Simplify.Typing using (eqW-sound)
open import Anamorph.Flow.Model
open import Anamorph.Flow.Prop using (flagVar; retName; flagReg; wasReg; retReg; regsOf)
open import Anamorph.Prim.Names.Laws using (eqS; eqS-refl; bool; if-T; if-F; T≢F)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Prim.Names.Laws using (&&-T; ||-T)
import Haskell.Prim.Tuple as HT
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; lcRegAt)
open import Anamorph.Flow.Live.Parts using (all-In)
open import Anamorph.Flow.Model.RegFile using (module ModelRF)
open import Anamorph.Flow.Sem using (RegFile)
open import Anamorph.Flow.Live using (lcSplit; lcParts; lcOverlaps)

-- The table grows: a width it gave a name, it gives still.
Mono : List Reg → List Reg → Set
Mono t t′ = ∀ n w → widthIn t n ≡ Just w → widthIn t′ n ≡ Just w

Just≢Nothing : ∀ {A : Set} {x : A} → Just x ≡ Nothing → ⊥
Just≢Nothing ()

just-inj : ∀ {A : Set} {x y : A} → Just x ≡ Just y → x ≡ y
just-inj refl = refl

-- At a name the table had none for: the new entry.
new-b : ∀ r t n w (b : Bool) → (regName r == n) ≡ b → widthIn t (regName r) ≡ Nothing → widthIn t n ≡ Just w
      → (if b then Just (regW r) else widthIn t n) ≡ Just w
new-b r t n w True  e hn hw = ⊥-elim (Just≢Nothing (trans (sym hw) (trans (cong (widthIn t) (sym (eqS (regName r) n e))) hn)))
new-b r t n w False e hn hw = hw

mono-eq : ∀ t t′ (b : Bool) → (if b then Just t else Nothing) ≡ Just t′ → Mono t t′
mono-eq t .t True  refl n w hw = hw
mono-eq t t′ False ()

addAt-mono : ∀ t r (m : Maybe W) t′ → widthIn t (regName r) ≡ m → addAt t r m ≡ Just t′ → Mono t t′
addAt-mono t r Nothing  .(r ∷ t) hm refl n w hw = new-b r t n w (regName r == n) refl hm hw
addAt-mono t r (Just v) t′ hm ha = mono-eq t t′ (eqW v (regW r)) ha

new-eq : ∀ t r v t′ (b : Bool) → eqW v (regW r) ≡ b → widthIn t (regName r) ≡ Just v
       → (if b then Just t else Nothing) ≡ Just t′ → widthIn t′ (regName r) ≡ Just (regW r)
new-eq t r v .t True  e hm refl = trans hm (cong Just (eqW-sound v (regW r) e))
new-eq t r v t′ False e hm ()

-- The register added: at its width.
addAt-new : ∀ t r (m : Maybe W) t′ → widthIn t (regName r) ≡ m → addAt t r m ≡ Just t′ → widthIn t′ (regName r) ≡ Just (regW r)
addAt-new t r Nothing  .(r ∷ t) hm refl = if-T (eqS-refl (regName r))
addAt-new t r (Just v) t′ hm ha = new-eq t r v t′ (eqW v (regW r)) refl hm ha

-- A table refused stays so.
from-nothing : ∀ rs → tableFrom Nothing rs ≡ Nothing
from-nothing []       = refl
from-nothing (r ∷ rs) = from-nothing rs

Fit : List Reg → List Reg → Set
Fit t rs = ∀ x → In x rs → widthIn t (regName x) ≡ Just (regW x)

fold-join : ∀ rs t0 r t1 t → addAt t0 r (widthIn t0 (regName r)) ≡ Just t1 → Mono t1 t × Fit t rs → Mono t0 t × Fit t (r ∷ rs)
fold-join rs t0 r t1 t e (mo , at) =
  (λ n w hw → mo n w (addAt-mono t0 r (widthIn t0 (regName r)) t1 refl e n w hw)) ,
  (λ { x in-here → mo (regName r) (regW r) (addAt-new t0 r (widthIn t0 (regName r)) t1 refl e) ; x (in-there i) → at x i })

mutual
  fold-ok : ∀ rs t0 t → tableFrom (Just t0) rs ≡ Just t → Mono t0 t × Fit t rs
  fold-ok []       t0 .t0 refl = (λ n w h → h) , (λ x ())
  fold-ok (r ∷ rs) t0 t h = fold-step rs t0 r t (addAt t0 r (widthIn t0 (regName r))) refl h

  fold-step : ∀ rs t0 r t (m : Maybe (List Reg)) → addAt t0 r (widthIn t0 (regName r)) ≡ m → tableFrom m rs ≡ Just t
            → Mono t0 t × Fit t (r ∷ rs)
  fold-step rs t0 r t Nothing   e h = ⊥-elim (Just≢Nothing (trans (sym h) (from-nothing rs)))
  fold-step rs t0 r t (Just t1) e h = fold-join rs t0 r t1 t e (fold-ok rs t1 t h)

-- Where the check passes: every register at the table's width for it.
table-fits : ∀ rs t → widthTable rs ≡ Just t → Fit t rs
table-fits rs t h = proj₂ (fold-ok rs [] t h)

-- ---------------------------------------------------------------------------
-- Membership in the code's registers.

in-++ˡ : ∀ {A : Set} (x : A) (xs ys : List A) → In x xs → In x (xs ++ ys)
in-++ˡ x (y ∷ xs) ys in-here      = in-here
in-++ˡ x (y ∷ xs) ys (in-there i) = in-there (in-++ˡ x xs ys i)

in-++ʳ : ∀ {A : Set} (x : A) (xs ys : List A) → In x ys → In x (xs ++ ys)
in-++ʳ x []       ys i = i
in-++ʳ x (y ∷ xs) ys i = in-there (in-++ʳ x xs ys i)

in-cm : ∀ {A B : Set} (f : A → List B) (y : B) (x : A) (xs : List A) → In x xs → In y (f x) → In y (concatMap f xs)
in-cm f y x (x′ ∷ xs) in-here      j = in-++ˡ y (f x) (concatMap f xs) j
in-cm f y x (x′ ∷ xs) (in-there i) j = in-++ʳ y (f x′) (concatMap f xs) (in-cm f y x xs i j)

in-++-inv-∷ : ∀ {A : Set} (x y : A) (xs ys : List A) → In x xs ⊎ In x ys → In x (y ∷ xs) ⊎ In x ys
in-++-inv-∷ x y xs ys (inj₁ i) = inj₁ (in-there i)
in-++-inv-∷ x y xs ys (inj₂ i) = inj₂ i

in-++-inv : ∀ {A : Set} (x : A) (xs ys : List A) → In x (xs ++ ys) → In x xs ⊎ In x ys
in-++-inv x []       ys i            = inj₂ i
in-++-inv x (y ∷ xs) ys in-here      = inj₁ in-here
in-++-inv x (y ∷ xs) ys (in-there i) = in-++-inv-∷ x y xs ys (in-++-inv x xs ys i)

cm-there : ∀ {A B : Set} (f : A → List B) (y : B) (x : A) (xs : List A) → Σ A (λ x′ → In x′ xs × In y (f x′)) → Σ A (λ x′ → In x′ (x ∷ xs) × In y (f x′))
cm-there f y x xs (x′ , i , j) = x′ , in-there i , j

cm-inv-or : ∀ {A B : Set} (f : A → List B) (y : B) (x : A) (xs : List A) → In y (f x) ⊎ In y (concatMap f xs)
          → (In y (concatMap f xs) → Σ A (λ x′ → In x′ xs × In y (f x′))) → Σ A (λ x′ → In x′ (x ∷ xs) × In y (f x′))
cm-inv-or f y x xs (inj₁ j) k = x , in-here , j
cm-inv-or f y x xs (inj₂ j) k = cm-there f y x xs (k j)

in-cm-inv : ∀ {A B : Set} (f : A → List B) (y : B) (xs : List A) → In y (concatMap f xs) → Σ A (λ x → In x xs × In y (f x))
in-cm-inv f y (x ∷ xs) i = cm-inv-or f y x xs (in-++-inv y (f x) (concatMap f xs) i) (in-cm-inv f y xs)

-- A register of a block of a version: among them.
in-all : ∀ vs v b r → In v vs → In b v → In r (regsOfB b) → In r (allRegs vs)
in-all vs v b r iv ib ir = in-cm (concatMap regsOfB) r v vs iv (in-cm regsOfB r b v ib ir)

-- What a statement writes, among its registers; a statement's, among its
-- block's.
assign-in : ∀ r e → In r (regsOfS (Assign r e))
assign-in r e = in-here

res-in : ∀ t c (args : List Arg) (rs : List Res) x → In x rs → In (resVar x) (regsOfS (Call t c args rs))
res-in t c args rs x i =
  in-++ʳ (resVar x) (regsOf t) (concatMap (λ a → argReg a ∷ regsOf (argVal a)) args ++ concatMap (λ y → resVar y ∷ resReg y ∷ []) rs)
    (in-++ʳ (resVar x) (concatMap (λ a → argReg a ∷ regsOf (argVal a)) args) (concatMap (λ y → resVar y ∷ resReg y ∷ []) rs)
      (in-cm (λ y → resVar y ∷ resReg y ∷ []) (resVar x) x rs i in-here))

ret-in : ∀ (xs : List Arg) a → In a xs → In (argReg a) (regsOfT (TRet xs))
ret-in xs a i = in-cm (λ y → argReg y ∷ regsOf (argVal y)) (argReg a) a xs i in-here

stmt-in : ∀ b s r → In s (bStmts b) → In r (regsOfS s) → In r (regsOfB b)
stmt-in b s r is ir = in-++ˡ r (concatMap regsOfS (bStmts b)) (regsOfT (bTerm b)) (in-cm regsOfS r s (bStmts b) is ir)

term-in : ∀ b r → In r (regsOfT (bTerm b)) → In r (regsOfB b)
term-in b r i = in-++ʳ r (concatMap regsOfS (bStmts b)) (regsOfT (bTerm b)) i

-- ---------------------------------------------------------------------------
-- A table's entries: registers it was made of.

Entry : List Reg → String → W → Set
Entry t n w = Σ Reg (λ x → In x t × (regName x ≡ n × regW x ≡ w))

entry-there : ∀ r t n w → Entry t n w → Entry (r ∷ t) n w
entry-there r t n w (x , i , hn , hw) = x , in-there i , hn , hw

mutual
  entry-of : ∀ t n w → widthIn t n ≡ Just w → Entry t n w
  entry-of (r ∷ t) n w h = entry-b r t n w (regName r == n) refl h

  entry-b : ∀ r t n w (b : Bool) → (regName r == n) ≡ b → (if b then Just (regW r) else widthIn t n) ≡ Just w → Entry (r ∷ t) n w
  entry-b r t n w True  e h = r , in-here , eqS (regName r) n e , just-inj h
  entry-b r t n w False e h = entry-there r t n w (entry-of t n w h)

-- A table's entries are among what it was made of.
Made : List Reg → List Reg → List Reg → Set
Made t0 rs t = ∀ x → In x t → In x t0 ⊎ In x rs

made-eq : ∀ (t0 t1 : List Reg) (b : Bool) → (if b then Just t0 else Nothing) ≡ Just t1 → ∀ x → In x t1 → In x t0
made-eq t0 .t0 True  refl x i = i
made-eq t0 t1  False () x i

made-at : ∀ (t0 : List Reg) (r : Reg) (m : Maybe W) (t1 : List Reg) → addAt t0 r m ≡ Just t1 → ∀ x → In x t1 → In x t0 ⊎ In x (r ∷ [])
made-at t0 r Nothing  .(r ∷ t0) refl x in-here      = inj₂ in-here
made-at t0 r Nothing  .(r ∷ t0) refl x (in-there i) = inj₁ i
made-at t0 r (Just v) t1 e x i = inj₁ (made-eq t0 t1 (eqW v (regW r)) e x i)

made-one : ∀ (t0 : List Reg) (r : Reg) (rs : List Reg) (x : Reg) → In x t0 ⊎ In x (r ∷ []) → In x t0 ⊎ In x (r ∷ rs)
made-one t0 r rs x (inj₁ i)      = inj₁ i
made-one t0 r rs x (inj₂ in-here) = inj₂ in-here

made-or : ∀ (t0 : List Reg) (r : Reg) (rs t1 : List Reg) (x : Reg) → In x t1 ⊎ In x rs → (In x t1 → In x t0 ⊎ In x (r ∷ [])) → In x t0 ⊎ In x (r ∷ rs)
made-or t0 r rs t1 x (inj₂ i) h1 = inj₂ (in-there i)
made-or t0 r rs t1 x (inj₁ i) h1 = made-one t0 r rs x (h1 i)

made-join : ∀ (t0 : List Reg) (r : Reg) (rs t1 t : List Reg) → (∀ x → In x t1 → In x t0 ⊎ In x (r ∷ [])) → Made t1 rs t → Made t0 (r ∷ rs) t
made-join t0 r rs t1 t h1 h x i = made-or t0 r rs t1 x (h x i) (h1 x)

mutual
  made-ok : ∀ rs t0 t → tableFrom (Just t0) rs ≡ Just t → Made t0 rs t
  made-ok []       t0 .t0 refl x i = inj₁ i
  made-ok (r ∷ rs) t0 t h = made-step rs t0 r t (addAt t0 r (widthIn t0 (regName r))) refl h

  made-step : ∀ rs t0 r t (m : Maybe (List Reg)) → addAt t0 r (widthIn t0 (regName r)) ≡ m → tableFrom m rs ≡ Just t → Made t0 (r ∷ rs) t
  made-step rs t0 r t Nothing   e h = ⊥-elim (Just≢Nothing (trans (sym h) (from-nothing rs)))
  made-step rs t0 r t (Just t1) e h = made-join t0 r rs t1 t (made-at t0 r (widthIn t0 (regName r)) t1 e) (made-ok rs t1 t h)

-- A name the table gives a width: an entry of what it was made of.
made-in : ∀ rs x n w → In x [] ⊎ In x rs → regName x ≡ n → regW x ≡ w → Entry rs n w
made-in rs x n w (inj₁ ())
made-in rs x n w (inj₂ i) hn hw = x , i , hn , hw

from-made : ∀ rs t n w → Made [] rs t → Entry t n w → Entry rs n w
from-made rs t n w m (x , i , hn , hw) = made-in rs x n w (m x i) hn hw

table-entry : ∀ rs t n w → widthTable rs ≡ Just t → widthIn t n ≡ Just w → Entry rs n w
table-entry rs t n w h hw = from-made rs t n w (made-ok rs [] t h) (entry-of t n w hw)

-- ---------------------------------------------------------------------------
-- The function's file.

-- A name's width in the function's file.
toW : Maybe W → DM.Maybe ℕ
toW Nothing  = dnothing
toW (Just w) = djust (bits w)

widthsOf : List Reg → List (List Block) → String → DM.Maybe ℕ
widthsOf machs vs n = toW (widthIn (tableOf machs vs) n)

table-just : ∀ es (m : Maybe (List Reg)) → widthTable es ≡ m → isJust m ≡ True → Σ (List Reg) (λ t → widthTable es ≡ Just t × HP.maybe [] (λ t → t) m ≡ t)
table-just es (Just t) e h = t , e , refl

-- A name propagation makes: of its shape (Prop.Rel's Fresh).
Made′ : String → Set
Made′ n = Σ String (λ k → n ≡ flagVar k ⊎ (n ≡ flagVar k ++ "_was" ⊎ n ≡ retName k))

derived-made : ∀ y x → In x (derivedOf y) → Made′ (regName x)
derived-made y .(flagReg y) in-here                       = regName y , inj₁ refl
derived-made y .(wasReg y)  (in-there in-here)            = regName y , inj₂ (inj₁ refl)
derived-made y .(retReg y)  (in-there (in-there in-here)) = regName y , inj₂ (inj₂ refl)

eqMW-sound : ∀ a b → eqMW a b ≡ True → a ≡ b
eqMW-sound Nothing  Nothing  h = refl
eqMW-sound (Just u) (Just v) h = cong Just (eqW-sound u v h)
eqMW-sound Nothing  (Just v) ()
eqMW-sound (Just u) Nothing  ()

any-there : ∀ {A : Set} (g : A → Bool) (x : A) (xs : List A) → Σ A (λ y → In y xs × g y ≡ True) → Σ A (λ y → In y (x ∷ xs) × g y ≡ True)
any-there g x xs (y , i , h) = y , in-there i , h

-- Of a list some element of which passes: that one.
any-or : ∀ {A : Set} (g : A → Bool) (x : A) (xs : List A) → g x ≡ True ⊎ any g xs ≡ True
       → (any g xs ≡ True → Σ A (λ y → In y xs × g y ≡ True)) → Σ A (λ y → In y (x ∷ xs) × g y ≡ True)
any-or g x xs (inj₁ h) k = x , in-here , h
any-or g x xs (inj₂ h) k = any-there g x xs (k h)

any-In : ∀ {A : Set} (g : A → Bool) (xs : List A) → any g xs ≡ True → Σ A (λ y → In y xs × g y ≡ True)
any-In g []       ()
any-In g (x ∷ xs) h = any-or g x xs (||-T {g x} h) (any-In g xs)

-- The name guardDef gives: the definition's own, or one the list gives in
-- its place.
Given : List (String HT.× String) → String → String → Set
Given bases n v = Σ (String HT.× String) (λ p → In p bases × ((HT.fst p == n && HT.snd p == v) ≡ True))

guard-b : ∀ (bases : List (String HT.× String)) (f : Integer → Integer → String → String) (a i : Integer) (v : String) (b : Bool)
        → any (λ p → HT.fst p == f a i v && HT.snd p == v) bases ≡ b
        → (if b then f a i v else v) ≡ v ⊎ Given bases (if b then f a i v else v) v
guard-b bases f a i v True  e = inj₂ (any-In (λ p → HT.fst p == f a i v && HT.snd p == v) bases e)
guard-b bases f a i v False e = inj₁ refl

guard-or : ∀ (bases : List (String HT.× String)) (f : Integer → Integer → String → String) (a i : Integer) (v : String) → guardDef bases f a i v ≡ v ⊎ Given bases (guardDef bases f a i v) v
guard-or bases f a i v = guard-b bases f a i v (any (λ p → HT.fst p == f a i v && HT.snd p == v) bases) refl

-- ---------------------------------------------------------------------------
-- Where the check passes: every register of the code fits the file whose
-- names have the table's widths; so does a machine register, and what
-- propagation makes of either.

module CodeFits (cfg : LiveCfg) (rows : Rows) (machs : List Reg) (vs : List (List Block))
  -- the machine's registers, listed, each named so
  (machs-all : ∀ n q → lcRegAt cfg n ≡ Just q → In q machs)
  (mach-named : ∀ n q → lcRegAt cfg n ≡ Just q → regName q ≡ n)
  (ok : widthsOne (lcRegAt cfg) machs vs ≡ True) where
  open ModelRF cfg rows (widthsOf machs vs) using (Fits; wOf; nameW)

  es : List Reg
  es = entriesOf machs vs

  tbl-ok : isJust (widthTable es) ≡ True
  tbl-ok = fst (&&-T {isJust (widthTable es)} ok)

  mach-ok : all (machAt (lcRegAt cfg)) es ≡ True
  mach-ok = snd (&&-T {isJust (widthTable es)} ok)

  T : List Reg
  T = tableOf machs vs

  tbl : Σ (List Reg) (λ t → widthTable es ≡ Just t × HP.maybe [] (λ t → t) (widthTable es) ≡ t)
  tbl = table-just es (widthTable es) refl tbl-ok

  fits-T : Fit T es
  fits-T x i = subst (λ t → widthIn t (regName x) ≡ Just (regW x)) (sym (proj₂ (proj₂ tbl)))
                 (table-fits es (proj₁ tbl) (proj₁ (proj₂ tbl)) x i)

  entry-T : ∀ n w → widthIn T n ≡ Just w → Entry es n w
  entry-T n w h = table-entry es (proj₁ tbl) n w (proj₁ (proj₂ tbl)) (subst (λ t → widthIn t n ≡ Just w) (proj₂ (proj₂ tbl)) h)

  fits-at : ∀ r (m : Maybe Reg) → widthIn T (regName r) ≡ Just (regW r) → HP.maybe True (λ q → eqW (regW q) (regW r)) m ≡ True
          → wOf m (widthsOf machs vs (regName r)) ≡ djust (bits (regW r))
  fits-at r Nothing  hw hm = cong toW hw
  fits-at r (Just q) hw hm = cong (λ w → djust (bits w)) (eqW-sound (regW q) (regW r) hm)

  -- An entry fits.
  entry-fits : ∀ r → In r es → Fits r
  entry-fits r i = fits-at r (lcRegAt cfg (regName r)) (fits-T r i) (all-In (machAt (lcRegAt cfg)) es r mach-ok i)

  -- Every register of every version.
  code-fits : ∀ r → In r (allRegs vs) → Fits r
  code-fits r i = entry-fits r (in-++ˡ r (allRegs vs) _ i)

  -- What propagation makes of a register of the code or of the machine.
  derived-fits : ∀ y x → In y (allRegs vs ++ machs) → In x (derivedOf y) → Fits x
  derived-fits y x iy ix = entry-fits x (in-++ʳ x (allRegs vs) _ (in-cm derivedOf x y (allRegs vs ++ machs) iy ix))

  -- A machine register: at its width (no check).
  mach-w : ∀ q (m : Maybe Reg) → m ≡ Just q → wOf m (widthsOf machs vs (regName q)) ≡ djust (bits (regW q))
  mach-w q .(Just q) refl = refl

  mach-fits : ∀ n q → lcRegAt cfg n ≡ Just q → Fits q
  mach-fits n q e = mach-w q (lcRegAt cfg (regName q)) (trans (cong (lcRegAt cfg) (mach-named n q e)) e)

  djust-inj : ∀ {a b : ℕ} → djust a ≡ djust b → a ≡ b
  djust-inj refl = refl

  -- Fits sees a register's name and its width's bits.
  fits-same : ∀ x y → regName x ≡ regName y → bits (regW x) ≡ bits (regW y) → Fits x → Fits y
  fits-same x y hn hb f = subst₂ (λ n b → nameW n ≡ djust b) hn hb f

  -- A register that fits, of no name propagation makes: one of the code or
  -- the machine's, of its name and width.
  Base : Reg → Set
  Base r = Σ Reg (λ y → In y (allRegs vs ++ machs) × (regName y ≡ regName r × bits (regW y) ≡ bits (regW r)))

  base-x : ∀ r w x → bits w ≡ bits (regW r) → (Made′ (regName r) → ⊥) → regName x ≡ regName r → regW x ≡ w
         → In x (allRegs vs) ⊎ In x (concatMap derivedOf (allRegs vs ++ machs)) → Base r
  base-x r w x hb nf hn hw (inj₁ i) = x , in-++ˡ x (allRegs vs) machs i , hn , trans (cong bits hw) hb
  base-x r w x hb nf hn hw (inj₂ j) =
    ⊥-elim (nf (subst Made′ hn (derived-made (proj₁ (in-cm-inv derivedOf x (allRegs vs ++ machs) j)) x
                                             (proj₂ (proj₂ (in-cm-inv derivedOf x (allRegs vs ++ machs) j))))))

  base-e : ∀ r w → bits w ≡ bits (regW r) → (Made′ (regName r) → ⊥) → Entry es (regName r) w → Base r
  base-e r w hb nf (x , i , hn , hw) = base-x r w x hb nf hn hw (in-++-inv x (allRegs vs) (concatMap derivedOf (allRegs vs ++ machs)) i)

  base-w : ∀ r (mw : Maybe W) → widthIn T (regName r) ≡ mw → toW mw ≡ djust (bits (regW r)) → (Made′ (regName r) → ⊥) → Base r
  base-w r Nothing  e () nf
  base-w r (Just w) e h  nf = base-e r w (djust-inj h) nf (entry-T (regName r) w e)

  base-m : ∀ r (m : Maybe Reg) → lcRegAt cfg (regName r) ≡ m → wOf m (widthsOf machs vs (regName r)) ≡ djust (bits (regW r))
         → (Made′ (regName r) → ⊥) → Base r
  base-m r (Just q) e h nf = q , in-++ʳ q (allRegs vs) machs (machs-all (regName r) q e) , mach-named (regName r) q e , djust-inj h
  base-m r Nothing  e h nf = base-w r (widthIn T (regName r)) refl h nf

  fresh-of : ∀ r → Base r → Fits (wasReg r) × (Fits (flagReg r) × Fits (retReg r))
  fresh-of r (y , iy , hn , hb) =
    fits-same (wasReg y) (wasReg r) (cong (λ n → flagVar n ++ "_was") hn) hb (derived-fits y (wasReg y) iy (in-there in-here)) ,
    fits-same (flagReg y) (flagReg r) (cong flagVar hn) hb (derived-fits y (flagReg y) iy in-here) ,
    fits-same (retReg y) (retReg r) (cong retName hn) hb (derived-fits y (retReg y) iy (in-there (in-there in-here)))

  -- Propagation's FreshOK.fresh-fit, of a name not its own.
  fresh-fit : ∀ r → Fits r → (Made′ (regName r) → ⊥) → Fits (wasReg r) × (Fits (flagReg r) × Fits (retReg r))
  fresh-fit r f nf = fresh-of r (base-m r (lcRegAt cfg (regName r)) refl f nf)

  -- A machine flag's copy (EntryCopies' flagFit).
  flag-fit : ∀ k q → lcRegAt cfg k ≡ Just q → Fits (MkReg (flagVar k) (regW q))
  flag-fit k q e =
    fits-same (flagReg q) (MkReg (flagVar k) (regW q)) (cong flagVar (mach-named k q e)) refl
      (derived-fits q (flagReg q) (in-++ʳ q (allRegs vs) machs (machs-all k q e)) in-here)

  -- A name's width in the file: nameWidth's.
  nw-m : ∀ n (m : Maybe Reg) → wOf m (toW (widthIn T n)) ≡ toW (HP.maybe (widthIn T n) (λ q → Just (regW q)) m)
  nw-m n Nothing  = refl
  nw-m n (Just q) = refl

  nameW-nw : ∀ n → nameW n ≡ toW (nameWidth (lcRegAt cfg) T n)
  nameW-nw n = nw-m n (lcRegAt cfg n)

  -- Webs' names, given in place of a definition's (guardDef): where the
  -- list passes basesOk, at the definition's width.
  module Bases (bases : List (String HT.× String)) (f : Integer → Integer → String → String)
               (bok : basesOk (lcRegAt cfg) machs vs bases ≡ True) where

    same-w : ∀ n v → Given bases n v → nameW n ≡ nameW v
    same-w n v (p , i , h) =
      trans (nameW-nw n)
        (trans (cong (λ x → toW (nameWidth (lcRegAt cfg) T x)) (sym (eqS (HT.fst p) n (fst (&&-T {HT.fst p == n} h)))))
          (trans (cong toW (eqMW-sound _ _ (all-In (λ q → eqMW (nameWidth (lcRegAt cfg) T (HT.fst q)) (nameWidth (lcRegAt cfg) T (HT.snd q))) bases p bok i)))
            (trans (cong (λ x → toW (nameWidth (lcRegAt cfg) T x)) (eqS (HT.snd p) v (snd (&&-T {HT.fst p == n} h))))
              (sym (nameW-nw v)))))

    web-or : ∀ (r : Reg) n → n ≡ regName r ⊎ Given bases n (regName r) → Fits r → Fits (MkReg n (regW r))
    web-or r n (inj₁ e) fr = subst (λ x → nameW x ≡ djust (bits (regW r))) (sym e) fr
    web-or r n (inj₂ g) fr = trans (same-w n (regName r) g) fr

    -- Webs' WebFits.
    web-fit : ∀ a i r → Fits r → Fits (MkReg (guardDef bases f a i (regName r)) (regW r))
    web-fit a i r fr = web-or r (guardDef bases f a i (regName r)) (guard-or bases f a i (regName r)) fr

  -- Progress: of the code of a version, every write fits the file, so
  -- no run of it is stuck on Fits (an assignment, a call's results, a
  -- return's registers).
  assign-fits : ∀ v b r e → In v vs → In b v → In (Assign r e) (bStmts b) → Fits r
  assign-fits v b r e iv ib is = code-fits r (in-all vs v b r iv ib (stmt-in b (Assign r e) r is (assign-in r e)))

  res-fits : ∀ v b t c args rs x → In v vs → In b v → In (Call t c args rs) (bStmts b) → In x rs → Fits (resVar x)
  res-fits v b t c args rs x iv ib is ix =
    code-fits (resVar x) (in-all vs v b (resVar x) iv ib (stmt-in b (Call t c args rs) (resVar x) is (res-in t c args rs x ix)))

  ret-fits : ∀ v b xs a → In v vs → In b v → bTerm b ≡ TRet xs → In a xs → Fits (argReg a)
  ret-fits v b xs a iv ib et ia =
    code-fits (argReg a) (in-all vs v b (argReg a) iv ib (term-in b (argReg a) (subst (λ t → In (argReg a) (regsOfT t)) (sym et) (ret-in xs a ia))))

-- ---------------------------------------------------------------------------
-- A function's register file: the model's, its names' widths the table's
-- of the function's versions. Its Fits is CodeFits' (the same file).

module FileOf (cfg : LiveCfg) (rows : Rows) (machs : List Reg) (vs : List (List Block))
  (rok       : rowsOk (lcRegAt cfg) rows ≡ True)
  (cfg-split : ∀ n → lcSplit cfg n ≡ splitOf rows (lcRegAt cfg) n)
  (cfg-parts : ∀ n → lcParts cfg n ≡ partsOf rows n)
  (cfg-ov    : ∀ n → lcOverlaps cfg n ≡ overlapsOf rows n) where
  open ModelRF cfg rows (widthsOf machs vs) using (module Proved)

  file : RegFile cfg
  file = Proved.regFile rok cfg-split cfg-parts cfg-ov

  fits-is : ∀ r → RegFile.Fits file r ≡ ModelRF.Fits cfg rows (widthsOf machs vs) r
  fits-is r = refl

