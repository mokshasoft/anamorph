-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- The structurer checked (plan 0.16, section 4, C4): the structured C of
-- a function against its blocks, directly on C2's meaning. Structure.hs
-- gives, with the tree, a table of each block's address and the position
-- in the tree where its code begins (data, not trusted: the label's, or
-- inside a condition for a block it merged). From each position the
-- tree's steps must make the block's statements, in order, and reach, by
-- steps that read nothing of the state (Cont's next), what its end does:
-- for a jump, the position the table gives its target (or, a target no
-- block, a goto out); for a test, its two targets from there (the test
-- left out: so both lead to the same code), or a test of the same
-- condition whose two
-- outcomes reach its two targets (or of its negation, the outcomes
-- swapped; a test of a junction or a negation taken part by part, as C
-- decides it); for a return, the same return (or
-- `return f(…)` of its last call); for a switch to labels, the same
-- switch, each target as a goto to it, or a structured switch whose arms
-- go where the cases do. The entry's position is reached from the body's
-- start. Anamorph.C.Check.Sound proves that then each run of the blocks
-- is one of the tree.
module Anamorph.C.Check where

open import Haskell.Prelude hiding (Eq)
open import Haskell.Data.Maybe using (isNothing)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Equal using (eqE)
open import Anamorph.IR.Simplify using (Fuel; Done; More)
open import Anamorph.Prim.Names using (AddrMap; lookupM)
open import Anamorph.Flow.Live using (byAddr)
open import Anamorph.C.Tree
open import Anamorph.C.Cont
open import Anamorph.C.Equal

-- The table: a block's address, the position its code begins at.
Tab : Set
Tab = List (Integer × Pos)
{-# COMPILE AGDA2HS Tab #-}

lookupT : Integer → Tab → Maybe Pos
lookupT _ []             = Nothing
lookupT a ((b , p) ∷ t) = if b == a then Just p else lookupT a t
{-# COMPILE AGDA2HS lookupT #-}

-- The negation of a one-bit test, as Structure.hs's negT writes it: a
-- comparison flipped, De Morgan, a negation dropped, else Not. (Not a
-- constant flipped by its literal, as Structure.hs does: a literal wider
-- than its width may be 0 as a value and not as written; such a tree
-- fails the check.)
flipRel : RelOp → Maybe RelOp
flipRel Eq       = Just Ne
flipRel Ne       = Just Eq
flipRel Lt       = Just Ge
flipRel Ge       = Just Lt
flipRel Gt       = Just Le
flipRel Le       = Just Gt
flipRel ULt      = Just UGe
flipRel UGe      = Just ULt
flipRel UGt      = Just ULe
flipRel ULe      = Just UGt
flipRel (FpIs _) = Nothing
{-# COMPILE AGDA2HS flipRel #-}

negT : Expr → Expr
negT (Rel o a b)      = maybe (Not (Rel o a b)) (λ o2 → Rel o2 a b) (flipRel o)
negT (Logic LAnd a b) = Logic LOr (negT a) (negT b)
negT (Logic LOr a b)  = Logic LAnd (negT a) (negT b)
negT (Not a)          = a
negT (Const w k)      = Not (Const w k)
negT (RegE r)         = Not (RegE r)
negT (MemE w a)       = Not (MemE w a)
negT (Bin o a b)      = Not (Bin o a b)
negT (Shift o a b)    = Not (Shift o a b)
negT (Un o a)         = Not (Un o a)
negT (ZExt w a)       = Not (ZExt w a)
negT (SExt w a)       = Not (SExt w a)
negT (Trunc w a)      = Not (Trunc w a)
negT (Sel c a b)      = Not (Sel c a b)
negT (Unk w x)        = Not (Unk w x)
{-# COMPILE AGDA2HS negT #-}

-- A test of a junction is its parts' tests, as C decides `&&` and `||`
-- (the second only if the first does not decide); a test of a negation
-- is its operand's, the outcomes swapped. (A step of the check, not of
-- C2: Anamorph.C.Check.Sound proves each keeps the runs.)
condNext : Pos → Maybe Pos
condNext (Cnd (Test (Logic LAnd a b)) t f) = Just (Cnd (Test a) (Cnd (Test b) t f) f)
condNext (Cnd (Test (Logic LOr a b)) t f)  = Just (Cnd (Test a) t (Cnd (Test b) t f))
condNext (Cnd (Test (Not a)) t f)          = Just (Cnd (Test a) f t)
condNext _                                 = Nothing
{-# COMPILE AGDA2HS condNext #-}

-- The check's steps that read nothing: C2's, else a condition's parts.
nextC : List CTree → Pos → Maybe Pos
nextC body p = maybe (condNext p) Just (next body p)
{-# COMPILE AGDA2HS nextC #-}

-- A position that holds, reached from p by steps that read nothing.
reachP : Fuel → List CTree → (Pos → Bool) → Pos → Bool
reachP Done     _    _  _ = False
reachP (More n) body ok p = ok p || maybe False (reachP n body ok) (nextC body p)
{-# COMPILE AGDA2HS reachP #-}

-- (a goto to no label of the body: out of the function, to g)
isOutT : List CTree → Integer → CTree → Bool
isOutT body g (CGoto l) = l == g && isNothing (findLabel l body Kstop)
isOutT _    _ _         = False
{-# COMPILE AGDA2HS isOutT #-}

isOut : List CTree → Integer → Pos → Bool
isOut body g (At (x ∷ _) _) = isOutT body g x
isOut _    _ _              = False
{-# COMPILE AGDA2HS isOut #-}

-- The end of the body.
isEnd : Pos → Bool
isEnd (At [] Kstop) = True
isEnd _             = False
{-# COMPILE AGDA2HS isEnd #-}

-- (the same return)
isRetT : List Arg → CTree → Bool
isRetT xs (CRet ys) = eqArgs xs ys
isRetT _  _         = False
{-# COMPILE AGDA2HS isRetT #-}

isRet : List Arg → Pos → Bool
isRet xs (At (x ∷ _) _) = isRetT xs x
isRet _  _              = False
{-# COMPILE AGDA2HS isRet #-}

-- A structured switch: where an arm picked (or none) goes on.
armPos : List CTree → Cont → Maybe (List CTree × List (List Label × List CTree)) → Pos
armPos ss k Nothing            = At ss k
armPos ss k (Just (b , later)) = At b (armsK later (Kswitch (Kseq ss k)))
{-# COMPILE AGDA2HS armPos #-}

labelKey : Label → List Integer
labelKey (Is v)  = v ∷ []
labelKey Default = []
{-# COMPILE AGDA2HS labelKey #-}

labelKeys : List Label → List Integer
labelKeys []       = []
labelKeys (l ∷ ls) = labelKey l ++ labelKeys ls
{-# COMPILE AGDA2HS labelKeys #-}

armKeys : List (List Label × List CTree) → List Integer
armKeys []               = []
armKeys ((ls , _) ∷ arms) = labelKeys ls ++ armKeys arms
{-# COMPILE AGDA2HS armKeys #-}

keysOf : List (List Integer × Integer) → List Integer
keysOf []               = []
keysOf ((ks , _) ∷ arms) = ks ++ keysOf arms
{-# COMPILE AGDA2HS keysOf #-}

caseKeys : Cases → List Integer
caseKeys (MkCases arms _) = keysOf arms
{-# COMPILE AGDA2HS caseKeys #-}

caseOther : Cases → Maybe Integer
caseOther (MkCases _ other) = other
{-# COMPILE AGDA2HS caseOther #-}

-- What a block's end returns: its own return, or by jumps through blocks
-- with no statements, theirs (a test that goes one way either way is a
-- jump, as matchT has it).
retEnds : Fuel → AddrMap Block → Term → Maybe (List Arg)
retEnds _        _  (TRet xs)    = Just xs
retEnds Done     _  _            = Nothing
retEnds (More n) bm (TGoto g)    = maybe Nothing (λ b → if null (bStmts b) then retEnds n bm (bTerm b) else Nothing) (lookupM g bm)
retEnds (More n) bm (TFall g)    = maybe Nothing (λ b → if null (bStmts b) then retEnds n bm (bTerm b) else Nothing) (lookupM g bm)
retEnds (More n) bm (TIf _ g h)  =
  if g == h then maybe Nothing (λ b → if null (bStmts b) then retEnds n bm (bTerm b) else Nothing) (lookupM g bm) else Nothing
retEnds _        _  _            = Nothing
{-# COMPILE AGDA2HS retEnds #-}

-- (`return f(…)` of a block's last call: the call, and a return of its
-- results)
retCallOk : Fuel → AddrMap Block → Stmt → Term → Bool
retCallOk n bm (Call _ _ _ rs) t = maybe False (λ xs → eqArgs xs (retArgs rs)) (retEnds n bm t)
retCallOk _ _  _               _ = False
{-# COMPILE AGDA2HS retCallOk #-}

mutual
  -- Where a jump to g goes: the table's position (g a block), or g's code
  -- made there (Structure.hs copies a short block that returns into each
  -- jump to it), or out.
  tgtOk : Fuel → Fuel → Fuel → List CTree → AddrMap Block → Tab → Integer → Pos → Bool
  tgtOk _  _        Done     _    _  _   _ _ = False
  tgtOk _  Done     (More n) body bm tab g p =
    if isNothing (lookupM g bm)
      then reachP n body (isOut body g) p
      else maybe False (λ q → reachP n body (eqPos q) p) (lookupT g tab)
  tgtOk nn (More d) (More n) body bm tab g p =
    if isNothing (lookupM g bm)
      then reachP n body (isOut body g) p
      else maybe False (λ q → reachP n body (eqPos q) p) (lookupT g tab)
           || maybe False (λ b → matchB nn d nn body bm tab p (bStmts b) (bTerm b)) (lookupM g bm)

  -- (a test of the condition c, its outcomes reaching g and h)
  isTest : Fuel → Fuel → Fuel → List CTree → AddrMap Block → Tab → Expr → Integer → Integer → Pos → Bool
  isTest nn d n body bm tab c g h (Cnd (Test x) t f) =
    (eqE c x && tgtOk nn d n body bm tab g t && tgtOk nn d n body bm tab h f)
    || (eqE (negT c) x && tgtOk nn d n body bm tab h t && tgtOk nn d n body bm tab g f)
  isTest _ _ _ _    _  _   _ _ _ _                  = False

  -- (the same switch to labels, each target as a goto to it)
  isSwitchT : Fuel → Fuel → Fuel → List CTree → AddrMap Block → Tab → Expr → Cases → CTree → Bool
  isSwitchT nn d n body bm tab e cs (CSwitch x ds) =
    eqE e x && eqCases cs ds && all (λ a → tgtOk nn d n body bm tab a (At (CGoto a ∷ []) Kstop)) (caseTargets cs)
  isSwitchT _ _ _ _    _  _   _ _  _              = False

  isSwitch : Fuel → Fuel → Fuel → List CTree → AddrMap Block → Tab → Expr → Cases → Pos → Bool
  isSwitch nn d n body bm tab e cs (At (x ∷ _) _) = isSwitchT nn d n body bm tab e cs x
  isSwitch _ _ _ _    _  _   _ _  _              = False

  -- Each value a case lists goes where the arm it picks does; a value none
  -- lists, when the switch has a default, to the arm of default (or out):
  -- then every value an arm lists is one a case lists. (A value no case
  -- lists, with no default, makes no run of the blocks.)
  isSwitchST : Fuel → Fuel → Fuel → List CTree → AddrMap Block → Tab → Expr → Cases → List CTree → Cont → CTree → Bool
  isSwitchST nn d n body bm tab e cs ss k (CSwitchS x arms) =
    eqE e x
    && all (λ v → maybe False (λ a → tgtOk nn d n body bm tab a (armPos ss k (pickArm v arms))) (caseFor cs v)) (caseKeys cs)
    && maybe True (λ g → all (λ v → elem v (caseKeys cs)) (armKeys arms)
                         && tgtOk nn d n body bm tab g (armPos ss k (pickBy (any isDefault) arms))) (caseOther cs)
  isSwitchST _ _ _ _    _  _   _ _  _  _ _ = False

  isSwitchS : Fuel → Fuel → Fuel → List CTree → AddrMap Block → Tab → Expr → Cases → Pos → Bool
  isSwitchS nn d n body bm tab e cs (At (x ∷ ss) k) = isSwitchST nn d n body bm tab e cs ss k x
  isSwitchS _ _ _ _    _  _   _ _  _               = False

  -- What a block's end does, from the position after its statements.
  matchT : Fuel → Fuel → Fuel → List CTree → AddrMap Block → Tab → Pos → Term → Bool
  matchT nn d n body bm tab p (TGoto g)      = tgtOk nn d n body bm tab g p
  matchT nn d n body bm tab p (TFall g)      = tgtOk nn d n body bm tab g p
  matchT _  _ n body _  _   p TEnd           = reachP n body isEnd p
  matchT _  _ n body _  _   p (TRet xs)      = reachP n body (isRet xs) p
  matchT nn d n body bm tab p (TIf c g h)    =
    reachP n body (isTest nn d n body bm tab c g h) p || (tgtOk nn d n body bm tab g p && tgtOk nn d n body bm tab h p)
  matchT nn d n body bm tab p (TSwitch e cs) = reachP n body (λ q → isSwitch nn d n body bm tab e cs q || isSwitchS nn d n body bm tab e cs q) p

  -- A block's statements from position p, then its end.
  matchB : Fuel → Fuel → Fuel → List CTree → AddrMap Block → Tab → Pos → List Stmt → Term → Bool
  matchB _ _ Done     _    _  _   _ _        _ = False
  matchB nn d (More n) body bm tab p []       t = matchT nn d n body bm tab p t
  matchB nn d (More n) body bm tab p (s ∷ ss) t =
    stmtAt nn d n body bm tab p s ss t || maybe False (λ p2 → matchB nn d n body bm tab p2 (s ∷ ss) t) (nextC body p)

  -- The statement s made at position p.
  stmtAt : Fuel → Fuel → Fuel → List CTree → AddrMap Block → Tab → Pos → Stmt → List Stmt → Term → Bool
  stmtAt nn d n body bm tab (At (CStmt s2 ∷ rest) k) s ss t = eqStmt s s2 && matchB nn d n body bm tab (At rest k) ss t
  stmtAt nn d n body bm tab (Cnd (After s2 d2) u f) s ss t = eqStmt s s2 && matchB nn d n body bm tab (Cnd d2 u f) ss t
  stmtAt nn d n body bm tab (At (CLoop (For i c u) b ∷ rest) k) s ss t =
    eqStmt s i && matchB nn d n body bm tab (Cnd c (At b (Kloop (For i c u) b (Kseq rest k))) (At [] (Kseq rest k))) ss t
  stmtAt nn d n body bm tab (At [] (Kloop (For i c u) b k)) s ss t =
    eqStmt s u && matchB nn d n body bm tab (Cnd c (At b (Kloop (For i c u) b k)) (At [] k)) ss t
  stmtAt _  _ n _    bm _   (At (CRetCall s2 ∷ _) _) s ss t = null ss && eqStmt s s2 && retCallOk n bm s2 t
  stmtAt _ _ _ _    _  _   _ _ _ _ = False
{-# COMPILE AGDA2HS tgtOk #-}
{-# COMPILE AGDA2HS isTest #-}
{-# COMPILE AGDA2HS isSwitchT #-}
{-# COMPILE AGDA2HS isSwitch #-}
{-# COMPILE AGDA2HS isSwitchST #-}
{-# COMPILE AGDA2HS isSwitchS #-}
{-# COMPILE AGDA2HS matchT #-}
{-# COMPILE AGDA2HS matchB #-}
{-# COMPILE AGDA2HS stmtAt #-}

-- (how deep a jump's target's code is looked for made in place)
inlineDepth : Fuel
inlineDepth = More (More (More (More Done)))
{-# COMPILE AGDA2HS inlineDepth #-}

-- A block of the table: its code from its position.
pairOk : Fuel → List CTree → AddrMap Block → Tab → Integer × Pos → Bool
pairOk n body bm tab (a , p) = maybe False (λ b → matchB n inlineDepth n body bm tab p (bStmts b) (bTerm b)) (lookupM a bm)
{-# COMPILE AGDA2HS pairOk #-}

-- The structured C of the blocks bs, entered at a0.
checkStruct : Fuel → List CTree → List Block → Integer → Tab → Bool
checkStruct n body bs a0 tab =
  maybe False (λ q → reachP n body (eqPos q) (At body Kstop)) (lookupT a0 tab)
  && all (pairOk n body (byAddr bs) tab) tab
{-# COMPILE AGDA2HS checkStruct #-}

-- ---------------------------------------------------------------------------
-- The table, found (not trusted: the check above judges it). The same
-- steps as matchB's, each target with the position its block's code is
-- handed over at; Haskell's worklist (Structure.hs) takes for a target
-- with a label the label's position, else the first handed over.

-- The first position, by steps that read nothing, that gives an answer.
firstR : {r : Set} → Fuel → List CTree → (Pos → Maybe r) → Pos → Maybe r
firstR Done     _    _ _ = Nothing
firstR (More n) body f p = maybe (maybe Nothing (firstR n body f) (nextC body p)) Just (f p)
{-# COMPILE AGDA2HS firstR #-}

atTest : Expr → Integer → Integer → Pos → Maybe (List (Integer × Pos))
atTest c g h (Cnd (Test x) t f) =
  if eqE c x then Just ((g , t) ∷ (h , f) ∷ [])
  else if eqE (negT c) x then Just ((h , t) ∷ (g , f) ∷ []) else Nothing
atTest _ _ _ _ = Nothing
{-# COMPILE AGDA2HS atTest #-}

atSwitchT : Cases → CTree → Maybe (List (Integer × Pos))
atSwitchT cs (CSwitch _ _) = Just (map (λ a → (a , At (CGoto a ∷ []) Kstop)) (caseTargets cs))
atSwitchT _  _             = Nothing
{-# COMPILE AGDA2HS atSwitchT #-}

atSwitchST : Cases → List CTree → Cont → CTree → Maybe (List (Integer × Pos))
atSwitchST cs ss k (CSwitchS _ arms) =
  Just (concatMap (λ v → maybe [] (λ a → (a , armPos ss k (pickArm v arms)) ∷ []) (caseFor cs v)) (caseKeys cs)
        ++ maybe [] (λ g → (g , armPos ss k (pickBy (any isDefault) arms)) ∷ []) (caseOther cs))
atSwitchST _  _  _ _ = Nothing
{-# COMPILE AGDA2HS atSwitchST #-}

atSwitch : Cases → Pos → Maybe (List (Integer × Pos))
atSwitch cs (At (x ∷ ss) k) = maybe (atSwitchST cs ss k x) Just (atSwitchT cs x)
atSwitch _  _               = Nothing
{-# COMPILE AGDA2HS atSwitch #-}

collectT : Fuel → List CTree → Pos → Term → Maybe (List (Integer × Pos))
collectT _ _    p (TGoto g)      = Just ((g , p) ∷ [])
collectT _ _    p (TFall g)      = Just ((g , p) ∷ [])
collectT _ _    _ TEnd           = Just []
collectT _ _    _ (TRet _)       = Just []
collectT n body p (TIf c g h)    =
  if g == h then Just ((g , p) ∷ []) else maybe (Just ((g , p) ∷ (h , p) ∷ [])) Just (firstR n body (atTest c g h) p)
collectT n body p (TSwitch _ cs) = firstR n body (atSwitch cs) p
{-# COMPILE AGDA2HS collectT #-}

mutual
  collectB : Fuel → List CTree → Pos → List Stmt → Term → Maybe (List (Integer × Pos))
  collectB Done     _    _ _        _ = Nothing
  collectB (More n) body p []       t = collectT n body p t
  collectB (More n) body p (s ∷ ss) t =
    maybe (maybe Nothing (λ p2 → collectB n body p2 (s ∷ ss) t) (nextC body p)) Just (collectAt n body p s ss t)

  collectAt : Fuel → List CTree → Pos → Stmt → List Stmt → Term → Maybe (List (Integer × Pos))
  collectAt n body (At (CStmt s2 ∷ rest) k) s ss t = if eqStmt s s2 then collectB n body (At rest k) ss t else Nothing
  collectAt n body (Cnd (After s2 d) u f) s ss t = if eqStmt s s2 then collectB n body (Cnd d u f) ss t else Nothing
  collectAt n body (At (CLoop (For i c u) b ∷ rest) k) s ss t =
    if eqStmt s i then collectB n body (Cnd c (At b (Kloop (For i c u) b (Kseq rest k))) (At [] (Kseq rest k))) ss t else Nothing
  collectAt n body (At [] (Kloop (For i c u) b k)) s ss t =
    if eqStmt s u then collectB n body (Cnd c (At b (Kloop (For i c u) b k)) (At [] k)) ss t else Nothing
  collectAt _ _    (At (CRetCall _ ∷ _) _) _ _ _ = Just []
  collectAt _ _    _ _ _ _ = Nothing
{-# COMPILE AGDA2HS collectB #-}
{-# COMPILE AGDA2HS collectAt #-}

-- Where a block's code handed over at p begins: as far as C2's steps that
-- read nothing go from p (to a step that reads the state, or one that
-- goes nowhere else), where each path to it goes too.
settle : Fuel → List CTree → Pos → Pos
settle Done     _    p = p
settle (More n) body p = maybe p (λ p2 → if eqPos p p2 then p else settle n body p2) (next body p)
{-# COMPILE AGDA2HS settle #-}

-- (the statement s made at this position)
headsWith : Stmt → Pos → Bool
headsWith s (At (CStmt s2 ∷ _) _)            = eqStmt s s2
headsWith s (Cnd (After s2 _) _ _)           = eqStmt s s2
headsWith s (At (CLoop (For i _ _) _ ∷ _) _) = eqStmt s i
headsWith s (At [] (Kloop (For _ _ u) _ _))  = eqStmt s u
headsWith s (At (CRetCall s2 ∷ _) _)         = eqStmt s s2
headsWith _ _                                = False
{-# COMPILE AGDA2HS headsWith #-}
