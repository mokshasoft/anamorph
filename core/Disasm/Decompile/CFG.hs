-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, FlexibleContexts, GADTs, KindSignatures, RankNTypes, StandaloneDeriving, TypeFamilies, TypeFamilyDependencies, UndecidableInstances #-}
-- | Lifting a whole function and cutting it into basic blocks.
--
-- Generic in the IR, through 'CfgStmt': the pipeline builds and transforms
-- blocks of the width-typed IR ("Disasm.IR.Typed", 'TBlock'). Blocks of the
-- 64-bit-pattern IR ('Block', by 'lowerBlock') are what the interpreter
-- runs, so the tests can compare a function before and after a pass.
--
-- A jump to another function is a call and a return ('tailCall'), so every
-- address in a terminator is a block of this function ('checkFunction').
module Disasm.Decompile.CFG
  ( CfgStmt(..)
  , BlockOf(..)
  , Term(..)
  , Block
  , TTerm(..)
  , Cases(..)
  , Label(..)
  , tableCases
  , mapCases
  , byTarget
  , caseFor
  , caseTargets
  , labelled
  , mapTTerm
  , mapTargets
  , ttermExprs
  , TBlock
  , lowerBlock
  , liftFunction
  , liftInsns
  , toBlocks
  , functionBlocks
  , checkFunction
  , linkReturns
  ) where

import           Data.Kind (Type)
import           Data.List (nub, stripPrefix)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Core
  ( Image(imgRead)
  , Instruction(insnAddr, insnOps, insnUnits)
  , Isa
  , Operand(Field)
  , unitAt
  )
import           Disasm.IR
  ( Expr(Const)
  , Reads(ReadsAny)
  , RegModel(rmLinkReg)
  , Stmt(Call, Goto, IfGoto, Ret, Set, Switch, Todo)
  , callChanges
  , rmOverlaps
  )
import qualified Disasm.IR.Lower as Lo
import qualified Disasm.IR.Typed as T
import           Numeric (showHex)

-- | What the CFG builder needs to know about a statement type.
class CfgStmt s where
  -- | The block terminator of this IR.
  type TermOf s = (t :: Type) | t -> s
  -- | Branch targets of a statement.
  targetOf :: s -> [Word64]
  -- | Ends a basic block: return, jump, conditional jump, switch.
  isTermS :: s -> Bool
  -- | Control does not fall through: return, jump, switch.
  noFall :: s -> Bool
  -- | A jump, and to where.
  gotoOf :: s -> Maybe Word64
  -- | A conditional jump.
  isIfGoto :: s -> Bool
  -- | A tail call to a function: the call, then a return.
  tailCall :: Word64 -> [s]
  -- | The body of a block for code that was not lifted (outside the
  -- lifting limits, or not decodable): an honest hole.
  holeAt :: Word64 -> [s]
  -- | The terminator of a block ending in this statement, given the next
  -- block's address.
  mkTerm :: s -> Maybe Word64 -> TermOf s
  -- | Fall through to an address.
  fallTo :: Word64 -> TermOf s
  -- | Lifting stopped here (unknown continuation).
  endT :: TermOf s
  -- | A return (its values are filled in later).
  retT :: TermOf s
  -- | Successors of a terminator.
  succsOf :: TermOf s -> [Word64]
  -- | The target of a terminator that is a plain jump.
  termGoto :: TermOf s -> Maybe Word64

data BlockOf s = Block
  { bStart :: !Word64
  , bStmts :: ![s]
  , bTerm  :: !(TermOf s)
  }

deriving instance (Show s, Show (TermOf s)) => Show (BlockOf s)

-- | Where each value of a switch goes: the values listed, and all others
-- (nothing: there are no others). The one form for a jump table and for a
-- switch made from comparisons.
data Cases = Cases { caseArms :: ![([Integer], Word64)], caseElse :: !(Maybe Word64) }
  deriving (Eq, Show)

-- | A jump table: the target of 0, 1, ...
tableCases :: [Word64] -> Cases
tableCases ts = byTarget [ ([i], t) | (i, t) <- zip [0 ..] ts ] Nothing

-- | Each target once.
byTarget :: [([Integer], Word64)] -> Maybe Word64 -> Cases
byTarget arms = Cases [ (concat [ ks | (ks, t') <- arms, t' == t ], t) | t <- nub (map snd arms) ]

mapCases :: (Word64 -> Word64) -> Cases -> Cases
mapCases f (Cases arms other) = byTarget [ (ks, f a) | (ks, a) <- arms ] (f <$> other)

caseFor :: Cases -> Integer -> Maybe Word64
caseFor (Cases arms other) k = case [ t | (ks, t) <- arms, k `elem` ks ] of
  t : _ -> Just t
  []    -> other

caseTargets :: Cases -> [Word64]
caseTargets = map snd . labelled

-- | A label in C.
data Label = Is !Integer | Default
  deriving (Eq, Show)

-- | Each target once, with its labels.
labelled :: Cases -> [([Label], Word64)]
labelled (Cases arms other) =
  [ (map Is ks ++ [ Default | other == Just t ], t) | (ks, t) <- arms ] ++ [ ([Default], t) | Just t <- [other], t `notElem` map snd arms ]

-- ---------------------------------------------------------------------------
-- The 64-bit-pattern IR

data Term
  = TRet   ![(String, Expr)]    -- ^ return; the returned values (filled in later)
  | TFall  !Word64              -- ^ fall through to addr
  | TGoto  !Word64
  | TIf    !Expr !Word64 !Word64   -- ^ cond, taken target, fallthrough
  | TSwitch !Expr !Cases
  | TEnd                        -- ^ lifting stopped here (unknown continuation)
  deriving (Eq, Show)

type Block = BlockOf Stmt

instance CfgStmt Stmt where
  type TermOf Stmt = Term
  targetOf s = case s of
    Goto t -> [t]
    IfGoto _ t -> [t]
    Switch _ ts -> ts
    _ -> []
  isTermS s = case s of
    Ret -> True
    Goto _ -> True
    IfGoto _ _ -> True
    Switch _ _ -> True
    _ -> False
  noFall s = case s of
    Ret -> True
    Goto _ -> True
    Switch _ _ -> True
    _ -> False
  gotoOf (Goto t) = Just t
  gotoOf _ = Nothing
  isIfGoto (IfGoto _ _) = True
  isIfGoto _ = False
  tailCall t = [Call (Const (toInteger t)) [] [] [], Ret]
  holeAt t = [Todo (notLifted t) ReadsAny]
  mkTerm s n = case (s, n) of
    (Ret, _) -> TRet []
    (Goto t, _) -> TGoto t
    (Switch e ts, _) -> TSwitch e (tableCases ts)
    (IfGoto c t, Just m) -> TIf c t m
    (IfGoto c t, Nothing) -> TIf c t t
    (_, Just m) -> TFall m
    (_, Nothing) -> TEnd
  fallTo = TFall
  endT = TEnd
  retT = TRet []
  succsOf t = case t of
    TFall n -> [n]
    TGoto g -> [g]
    TIf _ g n -> [g, n]
    TSwitch _ cs -> caseTargets cs
    _ -> []
  termGoto (TGoto g) = Just g
  termGoto _ = Nothing

-- ---------------------------------------------------------------------------
-- The width-typed IR

data TTerm where
  -- | return; the returned values (filled in later)
  TTRet :: ![T.Arg] -> TTerm
  TTFall :: !Word64 -> TTerm
  TTGoto :: !Word64 -> TTerm
  -- | cond, taken target, fallthrough
  TTIf :: !(T.Expr 'T.W1) -> !Word64 -> !Word64 -> TTerm
  TTSwitch :: !(T.Expr w) -> !Cases -> TTerm
  TTEnd :: TTerm

instance Show TTerm where
  show t = case t of
    TTRet as -> "ret " ++ show as
    TTFall n -> "fall " ++ show n
    TTGoto g -> "goto " ++ show g
    TTIf c g n -> "if " ++ show c ++ " " ++ show g ++ " " ++ show n
    TTSwitch e ts -> "switch " ++ show e ++ " " ++ show ts
    TTEnd -> "end"

type TBlock = BlockOf T.Stmt

instance CfgStmt T.Stmt where
  type TermOf T.Stmt = TTerm
  targetOf s = case s of
    T.Goto t -> [t]
    T.IfGoto _ t -> [t]
    T.Switch _ ts -> ts
    _ -> []
  isTermS s = case s of
    T.Ret -> True
    T.Goto _ -> True
    T.IfGoto _ _ -> True
    T.Switch _ _ -> True
    _ -> False
  noFall s = case s of
    T.Ret -> True
    T.Goto _ -> True
    T.Switch _ _ -> True
    _ -> False
  gotoOf (T.Goto t) = Just t
  gotoOf _ = Nothing
  isIfGoto (T.IfGoto _ _) = True
  isIfGoto _ = False
  -- a code address as a 64-bit constant (it lowers to the same constant)
  tailCall t = [T.Call (T.cnst (toInteger t) :: T.Expr 'T.W64) T.std [] [], T.Ret]
  holeAt t = [T.Todo (notLifted t) T.ReadsAny]
  mkTerm s n = case (s, n) of
    (T.Ret, _) -> TTRet []
    (T.Goto t, _) -> TTGoto t
    (T.Switch e ts, _) -> TTSwitch e (tableCases ts)
    (T.IfGoto c t, Just m) -> TTIf c t m
    (T.IfGoto c t, Nothing) -> TTIf c t t
    (_, Just m) -> TTFall m
    (_, Nothing) -> TTEnd
  fallTo = TTFall
  endT = TTEnd
  retT = TTRet []
  succsOf t = case t of
    TTFall n -> [n]
    TTGoto g -> [g]
    TTIf _ g n -> [g, n]
    TTSwitch _ cs -> caseTargets cs
    _ -> []
  termGoto (TTGoto g) = Just g
  termGoto _ = Nothing

-- | Apply a width-keeping function to the expressions of a terminator.
mapTTerm :: (forall w. T.Expr w -> T.Expr w) -> TTerm -> TTerm
mapTTerm f t = case t of
  TTRet as -> TTRet [ T.Arg r (f e) | T.Arg r e <- as ]
  TTIf c g n -> TTIf (f c) g n
  TTSwitch e ts -> TTSwitch (f e) ts
  _ -> t

-- | Send a terminator's edges elsewhere.
mapTargets :: (Word64 -> Word64) -> TTerm -> TTerm
mapTargets f t = case t of
  TTFall n -> TTFall (f n)
  TTGoto g -> TTGoto (f g)
  TTIf c g n -> TTIf c (f g) (f n)
  TTSwitch e cs -> TTSwitch e (mapCases f cs)
  TTRet _ -> t
  TTEnd -> t

ttermExprs :: TTerm -> [T.SomeExpr]
ttermExprs t = case t of
  TTRet as -> [ T.SomeExpr e | T.Arg _ e <- as ]
  TTIf c _ _ -> [T.SomeExpr c]
  TTSwitch e _ -> [T.SomeExpr e]
  _ -> []

-- | A typed block in the 64-bit-pattern IR.
lowerBlock :: TBlock -> Block
lowerBlock b = Block (bStart b) (map Lo.lowerStmt (bStmts b)) term
  where
    term = case bTerm b of
      -- a returned value is lowered as a write of its register is
      TTRet as -> TRet [ (T.regName r, v) | T.Arg r e <- as, Set _ v <- [Lo.lowerStmt (T.Set r e)] ]
      TTFall n -> TFall n
      TTGoto g -> TGoto g
      TTIf c g n -> TIf (Lo.exact c) g n
      TTSwitch e ts -> TSwitch (Lo.exact e) ts
      TTEnd -> TEnd

notLifted :: Word64 -> String
notLifted t = "code at 0x" ++ showHex t "" ++ " not lifted"

-- | A function's blocks: closed (every successor names a block, see
-- 'checkFunction'), the entry first, a jump to its own return address a
-- return ('linkReturns').
functionBlocks :: Isa -> RegModel -> (Instruction -> [T.Stmt]) -> S.Set Word64 -> Image -> Word64 -> [TBlock]
functionBlocks isa rm lift funcs img entry = toBlocks entry (linkReturns rm (liftInsns isa lift funcs img entry))

-- | A jump (a tail call through a register) to the link register's entry
-- value is a return: C28x helpers called with @FFC XAR7,addr@ return with
-- @LB *XAR7@, which TI code also uses for jump tables. The value is the
-- entry value when nothing in the function writes the register or one
-- that overlaps it (calls included, by their 'T.Conv'; not the jump
-- itself, which is lifted as a call and may change the register only after
-- it was read). Jumping to one's own return address is nothing else, so
-- the rule needs no more than that.
--
-- A jump is one instruction, lifted as a call and a return; a call through
-- the register and then a return (@LCR *XAR7; LRETR@) are two, and the
-- call is a call. So the rule takes each instruction's statements, which
-- blocks no longer tell apart.
linkReturns :: RegModel -> [(Word64, Word64, [T.Stmt])] -> [(Word64, Word64, [T.Stmt])]
linkReturns rm insns = case rmLinkReg rm of
  Just l | insns' <- [ (a, n, ret l ss) | (a, n, ss) <- insns ]
         , not (any (writes (rmOverlaps rm l)) (concat [ ss | (_, _, ss) <- insns' ])) -> insns'
  _ -> insns
  where
    writes ovl s = case s of
      T.Set r _ -> T.regName r `elem` ovl
      T.Call _ c _ rs -> any (`elem` ovl) (callChanges rm c rs)
      _ -> False
    ret l ss = case reverse ss of
      T.Ret : T.Call (T.RegE r) _ _ _ : before | T.regName r == l -> reverse (T.Ret : before)
      _ -> ss

-- | A function graph is closed: block starts are distinct and every
-- successor of a terminator is a block start. Built so by 'toBlocks';
-- the pipeline checks it again before structuring, after every pass
-- that rewrites terminators.
checkFunction :: CfgStmt s => [BlockOf s] -> Either String ()
checkFunction bs
  | S.size starts /= length bs = Left "two blocks start at one address"
  | (b, t) : _ <- dangling = Left ("block 0x" ++ showHex (bStart b) "" ++ " goes to 0x" ++ showHex t "" ++ ", which is no block")
  | otherwise = Right ()
  where
    starts = S.fromList (map bStart bs)
    dangling = [ (b, t) | b <- bs, t <- succsOf (bTerm b), t `S.notMember` starts ]

-- | Decode + lift from the entry by following control flow: every
-- fallthrough and every branch/jump-table target at or after the entry is
-- decoded (recursive descent), so code is only lifted when something
-- reaches it -- jump-table data is never decoded, and code between a table
-- and its first case is still found when a branch goes there.
--
-- @funcs@ are known function entries (direct call targets): an
-- unconditional jump to one of them is a tail call, lifted as a call
-- followed by a return, and is not followed. Any other target is code of
-- this function wherever it lies: compilers share tails between functions
-- (gcc's common "return -1" stub before the entry), and lifting a shared
-- tail into each function that branches to it keeps its meaning.
liftFunction :: CfgStmt s => Isa -> (Instruction -> [s]) -> S.Set Word64 -> Image -> Word64 -> [(Word64, [s])]
liftFunction isa liftInsn funcs img entry = [ (a, ss) | (a, _, ss) <- liftInsns isa liftInsn funcs img entry ]

-- | 'liftFunction' with each instruction's fall-through address (the
-- address after it): the next lifted address is not always that one (a
-- gap that did not decode, or a branch into the middle of an instruction).
liftInsns :: CfgStmt s => Isa -> (Instruction -> [s]) -> S.Set Word64 -> Image -> Word64 -> [(Word64, Word64, [s])]
liftInsns isa liftInsn funcs img entry =
  -- the entry's code first (passes start at the first block), then any
  -- shared tail lifted from before the entry, each in address order
  let (before, from) = span ((< entry) . fst) (M.toAscList (repeatBlocks (go M.empty M.empty [entry])))
  in [ (a, n, ss) | (a, (n, ss)) <- from ++ before ]
  where
    limit = entry + 0x10000
    lower = entry - min entry 0x10000
    go seen done [] = (seen, done)
    go seen done (a : work)
      | a `M.member` done || a < lower || a >= limit || M.size done > 4000 = go seen done work
      | otherwise = case decodeAfter seen img a of
          Left _ -> go seen done work
          Right insn ->
            let ss   = lifted insn
                next = after insn
                tgts = [ t | s <- ss, t <- targetOf s ]
                more = tgts ++ [ next | not (any noFall ss) ]
            in go (M.insert a insn seen) (insert insn ss done) (more ++ work)
    -- A decoder that looks back for what an instruction depends on (a
    -- Thumb-2 IT) says where it found that. It counts if it was run before
    -- this instruction; else it is something else that looks like it, and
    -- the instruction is decoded without it.
    decodeAfter seen im a = case unitAt isa im a of
      Right insn | p : _ <- [ fromInteger q | Field "after" q <- insnOps insn ], p `M.notMember` seen ->
        decodeAfter seen im { imgRead = \x -> if x == p then Nothing else imgRead im x } a
      r -> r
    lifted insn = concatMap tailCallOf (liftInsn insn)
    after insn  = insnAddr insn + fromIntegral (max 1 (insnUnits insn))
    insert insn = insertSplit (insnAddr insn : parts (insnAddr insn) (insnUnits insn)) (after insn)
    -- An instruction may say that the code after it, up to an address
    -- (@Field "until"@), is a loop (C28x RPTB). Nothing in that code says
    -- so: the instruction that ends there is lifted again, knowing where
    -- the loop starts (@Field "again"@). Only here is it known which
    -- instructions there are: the same bits elsewhere may be an operand.
    --
    -- Or it may say where a loop starts (@Field "starts:K"@ with that address:
    -- Hexagon @loop0@, K names the loop), and not where it ends: its end is
    -- an instruction that says it ends loop K (@Field "ends:K"@; which one:
    -- see @agains@), which is lifted again knowing the start
    -- (@Field "again:K"@ with it). One instruction may end two loops.
    repeatBlocks (seen, done) =
      M.foldrWithKey relift
        (foldr close done [ (insn, fromInteger end) | insn <- M.elems seen, Field "until" end <- insnOps insn ])
        agains
      where
        -- a loop's ends: the first that ends it on each path from its start
        -- (not through where another loop of the same counter is set up), of
        -- which a body with two ways through may have two;
        -- where the code is laid out does not say (a loop laid out rotated,
        -- entered in the middle, ends before it starts, and may be followed
        -- by another loop's end). If no path reaches one, the first after
        -- the start, else the last before it.
        agains = M.fromListWith (++)
          [ (insnAddr x, [Field ("again:" ++ k) s])
          | (k, s) <- starts, let ends = [ x | x <- M.elems seen, ends' k x ]
          , x <- case reach k (fromInteger s) of
                   found@(_ : _) -> found
                   [] -> take 1 $
                       [ x | x <- ends, insnAddr x >= fromInteger s
                           , null [ () | (k', s') <- starts, k' == k, s' > s, fromInteger s' <= insnAddr x ] ]
                       ++ reverse [ x | x <- ends, insnAddr x < fromInteger s ] ]
        ends' k x = ("ends:" ++ k) `elem` [ m | Field m _ <- insnOps x ]
        -- breadth first from the start, over what is lifted so far
        reach k s0 = bfs [s0] S.empty
          where
            bfs [] _ = []
            bfs (a : q) vis
              | a `S.member` vis = bfs q vis
              | Just x <- M.lookup a seen, ends' k x = x : bfs q (S.insert a vis)
              | Just x <- M.lookup a seen, a /= s0, ("starts:" ++ k) `elem` [ m | Field m _ <- insnOps x ] = bfs q (S.insert a vis)
              | Just (nxt, ss) <- M.lookup a done = bfs (q ++ concatMap targetOf ss ++ [ nxt | not (any noFall ss) ]) (S.insert a vis)
              | otherwise = bfs q (S.insert a vis)
        starts = nub [ (k, s) | insn <- M.elems seen, Field n s <- insnOps insn, Just k <- [stripPrefix "starts:" n] ]
        relift a fs done' = case M.lookup a seen of
          Just x -> let x' = x { insnOps = insnOps x ++ nub fs } in insert x' (lifted x') done'
          Nothing -> done'
        close (insn, end) done' =
          case [ x | x <- M.elems seen, insnAddr x > insnAddr insn, after x == end ] of
            x : _ -> let x' = x { insnOps = insnOps x ++ [Field "again" (toInteger (after insn))] } in insert x' (lifted x') done'
            []    -> insert insn (lifted insn ++ holeAt end) done'
    -- an instruction may branch in the middle of its statements (x86 rep
    -- movs: test rcx, one step, back to the start; a conditional return;
    -- a Hexagon packet with two jumps, of which the first taken wins);
    -- what comes after each branch becomes a block of its own, at the next
    -- of the addresses given: inside the instruction, where no other
    -- starts, or past all code if it has no more units
    insertSplit (a : as@(a' : _)) next ss done = case break isTermS ss of
      (pre, t : post@(_ : _)) | isIfGoto t -> insertSplit as next post (M.insert a (a', pre ++ [t]) done)
      _ -> M.insert a (next, ss) done
    insertSplit _ _ _ done = done
    parts a units = [ a + i | i <- [1 .. fromIntegral units - 1] ] ++ [ a + i * 2 ^ (48 :: Int) | i <- [1 ..] ]
    tailCallOf s = case gotoOf s of
      Just t | t /= entry, t `S.member` funcs -> tailCall t
      _ -> [s]

-- | Cut lifted instructions (address, fall-through address, statements)
-- into blocks, as the proved "Anamorph.Isa.Cut" does (the property tests
-- compare the two). The result is closed ('checkFunction'): an instruction
-- runs into the next one only when that one is its fall-through, and a
-- jump or fall-through to code that was not lifted goes to a block that
-- says so ('holeAt').
--
-- A block begins at each head: the entry, and every address an instruction
-- goes to other than by running into the next of the list. The last is not
-- only what jumps name: where code jumps into the middle of an instruction
-- (past a lock prefix), two instructions run on to one address and only one
-- is before it in the list. Were that address no head, the other would end
-- in a hole though the code is there.
--
-- Of no instructions there are no blocks, not a hole at the entry (which the
-- proved one makes): an address with no code is no function, and who asks
-- what it takes or returns is told nothing ("Disasm.Decompile.Program").
toBlocks :: CfgStmt s => Word64 -> [(Word64, Word64, [s])] -> [BlockOf s]
toBlocks _ [] = []
toBlocks entry insns = blocks ++ holes
  where
    heads    = S.fromList (entry : concat (zipWith goesTo insns (drop 1 (map (\(a, _, _) -> Just a) insns) ++ [Nothing])))
    goesTo (_, n, ss) after = case filter isTermS ss of
      t : _ -> succsOf (mkTerm t (Just n))
      []    -> [ n | after /= Just n ]
    blocks   = build heads insns
    starts   = S.fromList (map bStart blocks)
    holes    = [ Block t (holeAt t) endT | t <- S.toAscList (heads `S.difference` starts) ]

build :: CfgStmt s => S.Set Word64 -> [(Word64, Word64, [s])] -> [BlockOf s]
build leaders = goList
  where
    goList [] = []
    goList ((a, n, ss):rest) = blk : goList rest'
      where (blk, rest') = oneBlock a n ss rest
    oneBlock a n ss rest =
      let (effects, term, rest') = consume n ss rest
      in (Block a effects term, rest')

    consume n ss rest =
      case break isTermS ss of
        (eff, t : _) -> (eff, mkTerm t (Just n), rest)
        (eff, [])    ->
          case rest of
            ((a2, n2, ss2):more)
              | a2 == n, a2 `S.notMember` leaders ->
                  let (eff2, term2, rest2) = consume n2 ss2 more
                  in (eff ++ eff2, term2, rest2)
            _ -> (eff, fallTo n, rest)

