-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes, ScopedTypeVariables #-}
-- | The stack frame pass, on the typed IR: the stack pointer as its entry
-- value plus a constant everywhere, register save/restore pairs hidden,
-- and stack slots turned into variables.
module Disasm.Decompile.Frame
  ( argEscapes
  , Frame(..)
  , OnStack(..)
  , framePass
  , framePassS
  , mirrorRegs
  , stackSpAt
  , spPrinted
  , isLocal
  , isStackArg
  , slotName
  , slotPlain
  , Cell(..)
  , cellsOf
  , laidOut
  , stackArg
  , stackResults
  ) where

import qualified Anamorph.Flow.Frame.Pass as AF
import qualified Anamorph.Flow.Frame.Rets as AR
import qualified Anamorph.Flow.Frame.Slots as AS
import qualified Anamorph.Flow.Frame.Slots.Types as AT
import qualified Anamorph.Flow.Frame.Sp as A
import qualified Anamorph.Flow.Live as L (LiveCfg(lcDrop, lcMachine))
import qualified Anamorph.IR.Expr as AE (Expr(MemE), Reg(MkReg, regName), W(W16, W32, W64, W8))
import qualified Anamorph.IR.Stmt as US (Block(bStart, bStmts, bTerm), namesE, succsOf)
import           Data.List (isPrefixOf, nub, sort, sortOn, tails)
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe, isJust, isNothing, listToMaybe, mapMaybe)
import qualified Data.Set as S
import           Data.Type.Equality ((:~:)(Refl), testEquality)
import           Data.Word (Word64)
import           Disasm.Decompile.Bridge (blocksFrom, blockU, convB, exprB, regU)
import           Disasm.Decompile.CFG
  ( BlockOf(bStart, bStmts, bTerm)
  , CfgStmt(succsOf)
  , TBlock
  , TTerm(TTRet)
  , mapTTerm
  , ttermExprs
  )
import           Disasm.Decompile.Flow
  ( LiveCfg(LiveCfg, lcAll, lcAtRet, lcCallRd, lcResults, lcRm, lcSigs, lcUnit)
  , liveCfgA
  , slotOff
  , someRegOf
  )
import           Disasm.IR
  ( Control(Declared)
  , RegModel
        ( rmAddrBits, rmArgRegs, rmCallerSave, rmCallPush, rmControl, rmLinkReg, rmRareRets,
          rmRegs, rmRetRegs, rmSP, rmStackDown, rmVirtual )
  , callClobbers
  , callPushes
  , rmOverlaps
  , unitsIn
  )
import           Disasm.IR.Typed
  ( Arg(Arg)
  , BinOp(Add, And, Or)
  , Conv
  , Expr(Bin, Const, MemE, RegE, Shift)
  , Reg(Reg, regName, regW)
  , Res(Res)
  , ShOp(Shl, Shr)
  , SomeExpr(SomeExpr)
  , SomeReg(SomeReg)
  , SomeW(SomeW)
  , Stmt(Call, Intrinsic, Set, Store, Todo)
  , SW(SW64)
  , W(W64, W8)
  , bitsW
  , children
  , cnst
  , mapExpr
  , mapStmtExprs
  , regsOf
  , resize
  , signedAt
  , someBits
  , someName
  , someW
  , stmtExprs
  , stmtReads
  , subExprs
  , substWith
  , widthOf
  , withKnown
  )
import           Disasm.IR.Typed.Simplify (simplifyT)
import           Numeric (showHex)

data Frame = Frame
  { frBlocks  :: [TBlock]
  , frSaved   :: [String]             -- ^ registers whose save/restore was hidden
  , frLocals  :: M.Map String Int     -- ^ stack slots turned into variables, size in bits
  , frSlots   :: M.Map String Integer -- ^ their offsets from the entry stack pointer
  , frIncoming :: [(Integer, Int)]    -- ^ the stack arguments read from slots kept as
                                      --   memory, offset and size in bits
  , frAtEntry :: [TBlock]             -- ^ the code with every stack address as
                                      --   @sp0 + k@, before slots become variables
  , frNote    :: Maybe String         -- ^ why the frame was not (fully) analysed
  , frSpRange :: (Integer, Integer)   -- ^ lowest and highest stack-pointer offset from
                                      --   its entry value (the frame's extent, even where
                                      --   it is reached through a pointer)
  , frRewritten :: [US.Block]         -- ^ the stack pointer's rewrite (its first
                                      --   step), as the Agda gives it
  , frEscaped :: Bool                 -- ^ the frame's address escapes: the frame is
                                      --   kept as memory (then on
                                      --   the shared stack)
  , frSlotCheck :: Maybe ([Integer] -> (Integer -> [(Integer, AE.W)]) -> (Integer -> Bool) -> Bool, [(Integer, AE.W)], ([AT.Region], AT.FrameIO, [US.Block]))
                                      -- ^ where its slots are variables (the Agda's
                                      --   rewrite): the program's check of its calls'
                                      --   slots (given the functions whose address is
                                      --   taken and each one's own slots), its own, and
                                      --   its regions, lists and blocks (the program's
                                      --   check, Agda's progSlotsOk)
  , frBlocksU :: [US.Block]           -- ^ the function's code as the Agda's (the
                                      --   program's check: closed, its calls' targets)
  }

-- | The register model with the globals that mirror callee-saved registers
-- (@reg_r4@ for @r4@) in a frame printed as the theorem keeps it
-- (@--no-object-bounds@): each a variable the compiler has, written
-- and read as memory is, never dead.
mirrorRegs :: RegModel -> RegModel
mirrorRegs rm = rm { rmControl = \n -> case n of
  'r' : 'e' : 'g' : '_' : r | Just sr <- M.lookup r (rmRegs rm) ->
    Just (Declared ("extern volatile uint" ++ show (max 8 (someBits sr)) ++ "_t " ++ n ++ ";"))
  _ -> rmControl rm n }

-- | The variable for a stack slot, by its offset from the entry stack
-- pointer: the function's own, or one its caller filled.
slotName :: RegModel -> Integer -> String
slotName rm c
  | rmStackDown rm = if c < 0 then "local_" ++ hx (negate c) else "stk_" ++ hx c
  | otherwise      = if c >= 0 then "local_" ++ hx c else "stk_m" ++ hx (negate c)
  where hx k = showHex k ""

-- | A name 'slotName' gives.
isLocal :: String -> Bool
isLocal n = any (`isPrefixOf` n) ["local_", "stk_"]

-- | What a call's argument on the stack is called: the callee's name for
-- the slot (stk_m4), but written so that it is no variable's name (the
-- caller may have a stk_m4 of its own).
stackArg :: String -> String
stackArg = map (\ch -> if ch == '_' then '.' else ch)

-- | A call's argument or result on the stack named by its width too, where
-- the function has the slot at two widths (two callees, one taking 16 bits
-- there and one 32): one width per name, as the passes are proved over.
-- 'slotPlain' gives the slot's own name back, for printing.
slotAtWidth :: String -> Int -> String
slotAtWidth n w = n ++ ".w" ++ show w

slotPlain :: TBlock -> TBlock
slotPlain b = b { bStmts = map st (bStmts b), bTerm = case bTerm b of { TTRet as -> TTRet (map arg as); t -> t } }
  where
    st s = case s of
      Call t c as rs -> Call t c (map arg as) [ Res (reg m) v | Res m v <- rs ]
      _ -> s
    arg (Arg r e) = Arg (reg r) e
    reg :: Reg w -> Reg w
    reg r | isStackArg (regName r) = r { regName = "stk." ++ takeWhile (/= '.') (drop 4 (regName r)) }
          | otherwise = r

isStackArg :: String -> Bool
isStackArg = (== "stk.") . take 4

-- | One of the C's parameters on the stack: where it starts, its size in
-- bits, and the slots it has something of.
data Cell = Cell
  { clAt    :: !Integer
  , clBits  :: !Int
  , clSlots :: [(Integer, Int)]
  } deriving (Eq, Show)

-- | The C's parameters on the stack, for the slots a function reads. C
-- counts its parameters and machine code has them at places, so where the
-- stack grows down every word from the first to the last read is one: a
-- word nobody reads too, and one that is read in two parts. (64 bits are
-- one parameter on a 32-bit machine where C would put one there, and
-- nothing else reads a part of it; else they are two words, in memory the
-- same.) Where it grows up no order is known that the compilers keep: each
-- slot is one.
cellsOf :: RegModel -> [(Integer, Int)] -> [Cell]
cellsOf rm slots
  | rmStackDown rm = go (rmCallPush rm)
  | otherwise      = [ Cell c n [(c, n)] | (c, n) <- slots ]
  where
    word = rmAddrBits rm
    bytes n = toInteger n `div` 8
    end = maximum (0 : [ c + bytes n | (c, n) <- slots ])
    at p n = [ s | s@(c, k) <- slots, c < p + bytes n, p < c + bytes k ]
    go p
      | p >= end = []
      | (p, 64) `elem` slots, p `mod` 8 == 0, length (at p 64) == 1 = Cell p 64 [(p, 64)] : go (p + 8)
      | otherwise = Cell p word (at p word) : go (p + bytes word)

-- | A call's stack arguments as the C's parameters ('cellsOf'): of the
-- callee's, or through a pointer of those of all it may be.
laidOut :: RegModel -> (Integer -> Maybe [(Integer, Int)]) -> Stmt -> Stmt
laidOut rm slotsAt s = case s of
  Call t c as rs | rmStackDown rm, stack@(_ : _) <- [ a | a@(Arg r _) <- as, isStackArg (regName r) ] ->
    let given = [ ((k, bitsW (regW r)), a) | a@(Arg r _) <- stack, Just k <- [M.lookup (regName r) places] ]
        slots = case t of { Const g | Just own <- slotsAt g -> own; _ -> map fst given }
        places = M.fromList [ (stackArg (slotName rm k), k) | k <- [0 .. 4096] ]
    in if length given /= length stack then s
       else Call t c ([ a | a@(Arg r _) <- as, not (isStackArg (regName r)) ] ++ mapMaybe (passed given) (cellsOf rm slots)) rs
  _ -> s
  where
    passed given (Cell p n slots) = case [ a | (x, a) <- given, [x] == slots, fst x == p ] of
      [a] -> Just a
      _   -> do
        SomeW w <- someW n
        let parts = pieces S.empty (sortOn (\((c, k), _) -> (negate k, c)) [ g | g@((c, k), _) <- given, c < p + bytes n, p < c + bytes k ])
            part ((c, _), Arg _ e)
              | c <= p    = resize w (if c == p then e else Shift Shr e (places8 (p - c)))
              | otherwise = Shift Shl (resize w e) (places8 (c - p))
            zero = withKnown w (cnst 0)
        pure (Arg (Reg (stackArg (slotName rm p)) w) (if null parts then zero else foldr1 (Bin Or) (map part parts)))
      where
        -- (not those whose bytes another one has)
        pieces _ [] = []
        pieces have (x@((c, k), _) : xs)
          | mine `S.isSubsetOf` have = pieces have xs
          | otherwise                = x : pieces (S.union have mine) xs
          where mine = S.fromList [max c p .. min (c + bytes k) (p + bytes n) - 1]
    bytes k = toInteger k `div` 8
    places8 :: Integer -> Expr 'W8
    places8 k = cnst (8 * k)

-- | What a function does with its caller's stack: offsets from its own entry
-- stack pointer, and sizes in bits.
data OnStack = OnStack
  { osTakes  :: [(Integer, Int)]      -- ^ the stack arguments it reads
  , osLeaves :: [(Integer, Int)]      -- ^ the results it returns in them: hand
                                      --   written helpers do that (the C28x's
                                      --   64-bit division)
  }

-- | Express the stack pointer as @sp0 + k@ (sp0 = its value on entry) at
-- every point, then:
--
--  * drop the stack-pointer adjustments (they only allocate the frame);
--  * hide a register's save in the entry block and its restores right
--    before returning, when the slot is used for nothing else;
--  * when the frame's address never escapes (no pointer to a slot is
--    computed), turn each stack slot into a variable @local_N@ of the
--    widest read of it. A read or a write of a part of it (the low word of
--    a 32-bit value) reads or changes those bits of the variable; a write
--    wider than what is read (a @push@ that makes room for two bytes) sets
--    each variable in it. Only slots that overlap without one holding the
--    other stay memory. Calls are treated as reading them all, as outgoing
--    stack arguments live there.
--
-- If the stack pointer is ever set to something that is not a constant
-- offset, or two paths disagree, the function is left as it was.
--
-- @onStack@ gives, for a call target, what it does with the stack: the
-- caller's slots it reads become explicit arguments of the call, and those
-- it leaves results in are written with those after it. @leaves@ are the
-- results the function itself returns there.
framePass :: RegModel -> Int -> (SomeExpr -> OnStack) -> [(Integer, Int)] -> Word64 -> [TBlock] -> Frame
framePass = framePassS False False False []

-- | 'framePass', in a program whose stack is the shared stack
-- or not: in one, each call is told its callee's entry stack
-- pointer (@stack_sp = sp0 + k@, the stack laid out as the machine's).
-- And with the frame reached from outside it or not: the frame of a
-- function whose callee's frame address escapes is, the callee's stack
-- pointer being made of its own (what @va_arg@ reads so).
-- @rets@: the function's results, which each return is given (the Agda's
-- `retsAnn`, framePass's first step: formal/Anamorph/Flow/Frame/Rets.agda).
framePassS :: Bool -> Bool -> Bool -> [String] -> RegModel -> Int -> (SomeExpr -> OnStack) -> [(Integer, Int)] -> Word64 -> [TBlock] -> Frame
framePassS shared reached = framePassR shared reached reached

-- | 'framePassS', the frame reached (its saves its only regions) and on
-- the shared stack or not: one the program's closure holds (pReached) is,
-- its callers on it too; a plain frame the proved check refuses, given
-- the saves as its only regions again, is not (its callers may keep
-- what they pass it in variables: what it reads is on its own side).
framePassR :: Bool -> Bool -> Bool -> Bool -> [String] -> RegModel -> Int -> (SomeExpr -> OnStack) -> [(Integer, Int)] -> Word64 -> [TBlock] -> Frame
framePassR shared reached onShared raw rets rm unitBits onStack leaves entry bs0 = (case someRegOf rm <$> rmSP rm of
  Nothing -> Frame annotated [] M.empty M.empty [] annotated Nothing (0, 0) [] False Nothing annotatedU
  Just (SomeReg sp) -> withSp sp)
  where
   -- the results, as the Agda's registers, and the blocks with each return
   -- given them
   rsU = [ regU r | n <- rets, SomeReg r <- [someRegOf rm n] ]
   -- (the blocks the program's check reads, as the theorem's version
   -- after steps 1 and 2: formal/Anamorph/Flow/Pipeline/Frame.agda)
   annotatedU = AR.retsAnn cfgA rsU (map blockU bs0)
   annotated = blocksFrom bs0 annotatedU
   cfgA = liveCfgA LiveCfg { lcRm = rm, lcSigs = [], lcAll = S.empty, lcAtRet = const S.empty, lcCallRd = const S.empty
                           , lcResults = \_ _ -> [], lcUnit = unitBits }
   withSp :: forall ws. Reg ws -> Frame
   withSp sp =
    case spOffsets bs0 of
      Left why   -> Frame annotated [] M.empty M.empty [] [] (Just why) (0, 0) [] False Nothing annotatedU
      -- steps 1 and 2 are the Agda's, with the offsets checked
      -- (formal/Anamorph/Flow/Frame/Pass.agda's framePre: Sp.agda, proved in
      -- Sp/Sound.agda; dse by the pipeline's guard)
      Right offs -> case AF.framePre (toInteger unitBits) (rmStackDown rm) cfgA cfgD scA (toInteger entry) (offsetsA offs) rsU (map blockU bs0) of
        Nothing -> Frame annotated [] M.empty M.empty [] [] (Just "stack pointer offsets not checked") (0, 0) [] False Nothing annotatedU
        Just us2 -> (finish offs (spRange offs bs0) (blocksFrom bs0 us2))
                      { frRewritten = fromMaybe [] (A.spRewrite cfgA scA (toInteger entry) (offsetsA offs) annotatedU), frBlocksU = us2 }
    where
    -- (a frame on the shared stack: an access apart from its regions may be
    -- on its callers' side, Slots.agda's sideOk)
    scA = A.MkSpCfg (L.lcMachine cfgA) (regU sp) (rmOverlaps rm (regName sp)) onShared
    -- Every use of a register that holds a frame address now says so itself.
    -- A write of one that nothing reads any more goes, or it would count as
    -- the address escaping: setting up the frame pointer, and an epilogue
    -- that takes the stack pointer back from it (@adds r7, #28; mov sp, r7;
    -- pop {r7}@). Likewise a load from the frame: a @pop {r3, pc}@ that only
    -- gives up the space is no read of the slot. The Agda's dse, proved,
    -- with only such writes to drop: the caller may read the results, and
    -- what it expects to be kept.
    everything = M.keysSet (rmRegs rm)
    atReturn = S.fromList (rmRetRegs rm ++ rmRareRets rm) `S.union` (everything `S.difference` S.fromList (rmCallerSave rm))
    cfgD = (liveCfgA LiveCfg { lcRm = rm, lcSigs = [], lcAll = everything, lcAtRet = const atReturn, lcCallRd = const S.empty
                             , lcResults = \_ _ -> [], lcUnit = unitBits })
             { L.lcDrop = \_ e -> isJust (A.slotOff scA e) || case e of { AE.MemE _ a -> isJust (A.slotOff scA a); _ -> False }
                                 -- a value made of a frame address (flags of
                                 -- `adds r7, #12` with r7 the frame pointer)
                                 || A.sp0Name `elem` US.namesE e }
    offsetsA offs = M.fromList [ (toInteger a, st) | (a, st) <- M.toList offs ]
    sp0 = Reg "sp0" (regW sp)
    -- sp0 + k, at the stack pointer's width
    at :: Integer -> Expr ws
    at k = simplifyT (Bin Add (RegE sp0) (withKnown (regW sp) (cnst k)))
    -- sp0 + k at another width: a wider register holds the widened address
    atW :: SW v -> Integer -> Maybe (Expr v)
    atW v k = case coerceW v (at k) of
      Just e -> Just e
      Nothing | bitsW v > bitsW (regW sp) -> Just (simplifyT (Bin Add (resize v (RegE sp0)) (withKnown v (cnst k))))
              | otherwise -> Nothing
    -- sp0 + k as a 64-bit address, sp0 read at its own width (one width
    -- per name in a function); no machine's stack
    -- pointer is wider, so atW gives it
    addr0 :: Integer -> Expr 'W64
    addr0 k = fromMaybe (atSp0 k) (atW SW64 k)

    -- the stack pointer, and each register that holds a frame address here
    -- (a frame pointer): sp0 + its offset
    held :: (Integer, M.Map String Integer) -> Reg v -> Maybe (Expr v)
    held (o, fr) r
      | isSp r = atW (regW r) o
      | Just k <- M.lookup (regName r) fr = atW (regW r) k
      | otherwise = Nothing
    -- One statement's effect on (stack pointer offset, frame registers).
    spStep :: (Integer, M.Map String Integer) -> Stmt -> Maybe (Integer, M.Map String Integer)
    spStep (o, fr) x = case x of
      Set r e | isSp r -> (\o' -> (o', fr)) <$> val e
      Set r e -> let fr' = foldr M.delete fr (rmOverlaps rm (regName r))
                 in Just (o, maybe fr' (\k -> M.insert (regName r) k fr') (val e))
      Call _ c _ _ -> Just (o, foldr M.delete fr (concatMap (rmOverlaps rm) (callClobbers rm c)))
      Todo _ _ -> Just (o, M.empty)
      _ -> Just (o, fr)
      where
        val :: Expr v -> Maybe Integer
        val e = slotOff (simplifyT (substWith (held (o, fr)) e))

    isSp :: Reg v -> Bool
    isSp r = Just (regName r) == rmSP rm

    -- The stack pointer as sp0 + k at the start of every block, by forward
    -- dataflow. Other registers holding sp0 + k are tracked too (a frame
    -- pointer: @mov rbp, rsp@), so @mov rsp, rbp@ / @leave@ resolve even
    -- where the frame pointer is set up outside the entry block (gcc's
    -- shrink-wrapping: the prologue after an early-return test). At a join
    -- the stack pointer must agree; a frame register is kept where all
    -- paths agree on it.
    spOffsets bs = go (M.singleton entry (0, M.empty)) [entry]
      where
        byA = M.fromList [ (bStart b, b) | b <- bs ]
        go m [] = Right m
        go m (a : w) = case M.lookup a byA of
          Nothing -> go m w
          Just b  -> case foldl (\st x -> st >>= \st' -> spStep st' x) (Just (m M.! a)) (bStmts b) of
            Nothing -> Left "stack pointer not a constant offset"
            Just (o, _) | o /= 0, jumpsOut b -> Left "a jump to an address not known, with the stack frame still there (a jump table?)"
            Just st -> push m w st (succsOf (bTerm b))
        -- A jump through a register is lifted as a tail call. A function
        -- gives up its frame before one: with the frame still there, it is
        -- a jump within the function.
        jumpsOut b = case (bTerm b, reverse (bStmts b)) of
          (TTRet _, Call t _ _ _ : _) -> case t of { Const _ -> False; _ -> True }
          _ -> False
        push m w _ [] = go m w
        push m w st@(o, fr) (x : xs) = case M.lookup x m of
          Nothing -> push (M.insert x st m) (w ++ [x]) st xs
          Just (o', fr')
            | o' /= o   -> Left "stack depth differs between paths"
            | otherwise ->
                let fr2 = M.mapMaybe id (M.intersectionWith (\u v -> if u == v then Just u else Nothing) fr fr')
                in if M.size fr2 == M.size fr' then push m w st xs
                   else push (M.insert x (o, fr2) m) (w ++ [x]) st xs

    -- every offset the stack pointer takes: at block entries and after each
    -- statement
    spRange offs bs =
      let os = concat [ map fst (scanl (\st x -> fromMaybe st (spStep st x)) st0 (bStmts b))
                      | b <- bs, Just st0 <- [M.lookup (bStart b) offs] ]
      in (minimum (0 : os), maximum (0 : os))

    calleeSlots = osTakes . onStack

    -- what a call leaves in its caller's slots, as C gives it back: a
    -- callee known by name returns it with its result. Through a pointer
    -- no C type says which function it is, and the call returns one value:
    -- what it leaves stays in memory, where a callee on the shared stack
    -- puts it.
    leftBy t = case t of { SomeExpr (Const _) -> osLeaves (onStack t); _ -> [] }

    -- a stack argument's or result's name in this function: its slot's,
    -- with its width where the function has the slot at two
    slotArg c n
      | maybe False ((> 1) . S.size) (M.lookup c slotWidths) = slotAtWidth nm n
      | otherwise = nm
      where nm = stackArg (slotName rm c)
    slotWidths = M.fromListWith S.union
      [ (c, S.singleton n) | (c, n) <- leaves ++ calleeSlots (SomeExpr (Const (fromIntegral entry) :: Expr 'W64))
                                       ++ concat [ calleeSlots (SomeExpr t) ++ leftBy (SomeExpr t) | b <- bs0, Call t _ _ _ <- bStmts b ] ]

    finish offs range atEntry =
      let -- (a frame that never escapes keeps every store: a store that only
          -- makes room is a dead write of a region's variable, which the
          -- Agda's dse drops, proved; one that escapes, kept as memory,
          -- drops it here)
          bs1 = [ if bStart b == entry && escaped then b { bStmts = onlyRoom False (bStmts b) } else b | b <- bs1W ]
          bs1W = map withResults atEntry
          -- (the Agda's input: results on the stack are its own, step 3c)
          bs1A = atEntry
          accesses = concat [ accs (bStart b) i s | b <- bs1, (i, s) <- zip [0 :: Int ..] (bStmts b) ]
                     ++ [ (c, bitsW (widthOf m), (bStart b, length (bStmts b), Load Nothing))
                        | b <- bs1, SomeExpr e <- ttermExprs (bTerm b), SomeExpr m@(MemE x) <- subExprs e, Just c <- [slotOff x] ]
          escaped  = reached || any escapes (concatMap bStmts bs1W)
                     || any (\b -> or [ exprEscapes e | SomeExpr e <- ttermExprs (bTerm b) ]) bs1W
          span' (c, n) = (c, c + unitsIn unitBits n)
          overlap x y = let (a1, b1) = span' x; (a2, b2) = span' y in a1 < b2 && a2 < b1
          slots    = nub [ (c, n) | (c, n, _) <- accesses ]
          clashes x = any (\y -> y /= x && overlap x y) slots
          entryB   = M.lookup entry (M.fromList [ (bStart b, b) | b <- bs1 ])
          saves    = case entryB of
            Nothing -> []
            Just b  -> [ (c, bitsW (regW x), regName x, i)
                       | (i, Store a (RegE x)) <- zip [0 :: Int ..] (bStmts b)
                       , Just c <- [slotOff a]
                       , regName x `notElem` writtenBefore i (bStmts b)
                       , regName x `notElem` rmCallerSave rm || Just (regName x) == rmLinkReg rm
                       , not (isSp x), not (rmVirtual rm (regName x)) ]
          retBlock a = case M.lookup a (M.fromList [ (bStart b, b) | b <- bs1 ]) of
            Just b | TTRet _ <- bTerm b -> Just b
            _ -> Nothing
          isRestore x (blk, i, Load (Just y)) =
            y == x && isJust (retBlock blk)
            && maybe False (\b -> not (any ((x `elem`) . map someName . stmtReads) (needed (drop (i + 1) (bStmts b))))
                                  && x `notElem` termRegs (bTerm b)) (retBlock blk)
          isRestore _ _ = False
          -- without the flags of the value restored, which nothing tests
          needed ss = [ s | s : later <- tails ss
                          , case s of { Set r _ -> not (rmVirtual rm (regName r)) || regName r `elem` concatMap (map someName . stmtReads) later; _ -> True } ]
          -- (a register stored and never loaded again is no save: with the
          -- frame's address known, what reads it may be a pointer)
          goodSave (c, n, x, i) =
            not (clashes (c, n))
            && (not escaped || or [ True | (c', n', (_, _, Load _)) <- accesses, c' == c, n' == n ])
            && and [ case k of
                       Stored j -> blk == entry && j == i
                       Load _   -> isRestore x (blk, j', k)
                   | (c', n', (blk, j', k)) <- accesses, c' == c, n' == n ]
          hidden   = [ (c, n, x) | sv@(c, n, x, _) <- saves, goodSave sv ]
          hiddenAt = S.fromList [ c | (c, _, _) <- hidden ]
          -- what is read, here and by callees, and what is written and never
          -- read: one that holds every other it overlaps is a variable, if
          -- every write to it can be said in variables too
          readAt   = nub ([ (c, n) | (c, n, (_, _, Load _)) <- accesses ] ++ passed)
          writtenAt = nub [ (c, n) | (c, n, (_, _, Stored _)) <- accesses ]
          regions  = readAt ++ [ x | x <- writtenAt, not (any (overlap x) readAt) ]
          variables = settled [ x | x@(c, n) <- regions, isJust (someW n)
                                  , not (any (`S.member` hiddenAt) [c .. snd (span' x) - 1])
                                  , and [ holds x y | y <- regions, overlap x y ] ]
          settled xs | length ok == length xs = xs
                     | otherwise              = settled ok
            where ok = [ x | x <- xs, and [ any (`holds` w) xs || sets xs w | w <- writtenAt, overlap x w ] ]
          -- everything read in a slot is in variables inside it
          sets xs w = and [ any (\x -> holds x r && holds w x) xs | r <- regions, overlap r w ]
          holds x y = let (a1, b1) = span' x; (a2, b2) = span' y in a1 <= a2 && b2 <= b1
          locals   = if escaped then M.empty else
                       M.fromList [ (x, slotName rm c) | x@(c, _) <- variables ]
          -- the variable a slot is in, and the slot's lowest bit there
          inLocal s@(c, _) = listToMaybe [ (nm, n, fromInteger (c - c') * unitBits) | (w@(c', n), nm) <- M.toList locals, holds w s ]
          readLocal :: SW v -> Integer -> Maybe (Expr v)
          readLocal w c = do
            (nm, n, sh) <- inLocal (c, bitsW w)
            SomeW lw <- someW n
            let v = RegE (Reg nm lw)
            pure (resize w (if sh == 0 then v else Shift Shr v (bitNo sh)))
          writeLocal :: Expr v -> Integer -> Maybe [Stmt]
          writeLocal e c
            | Just s <- writePart e c = Just [s]
            | inside@(_ : _) <- [ (nm, x) | (x, nm) <- M.toList locals, holds slot x ], sets variables slot =
                -- (the value once: it may read memory, or the variables)
                -- (named by its width too: one width per name)
                let v       = Reg (slotName rm c ++ "_w" ++ show (bitsW (widthOf e))) (widthOf e)
                    (s0, u) = case e of { Const _ -> ([], e); _ -> ([Set v e], RegE v) }
                in Just (s0 ++ [ Set (Reg nm w) (resize w (Shift Shr u (bitNo (fromInteger (c' - c) * unitBits))))
                               | (nm, (c', n)) <- inside, Just (SomeW w) <- [someW n] ])
            | otherwise = Nothing
            where slot = (c, bitsW (widthOf e))
          writePart :: Expr v -> Integer -> Maybe Stmt
          writePart e c = do
            let k = bitsW (widthOf e)
            (nm, n, sh) <- inLocal (c, k)
            SomeW lw <- someW n
            let v    = Reg nm lw
                kept = 2 ^ n - 1 - (2 ^ k - 1) * 2 ^ sh :: Integer
                at'  = if sh == 0 then id else \x -> Shift Shl x (bitNo sh)
            pure (Set v (if k == n then resize lw e
                         else Bin Or (Bin And (RegE v) (withKnown lw (cnst kept))) (at' (resize lw e))))
          bitNo :: Int -> Expr 'W8
          bitNo = cnst . toInteger
          passed    = [ (stackBase rm conv o + c, n) | b <- bs1, Call t conv args _ <- bStmts b
                                          , Arg r k@(Const k') <- args, regName r == regName atSp, let o = signedAt k k'
                                          , (c, n) <- calleeSlots (SomeExpr t) ]
          stackRead = M.toList (M.fromListWith max [ (c, n) | (c, n, (_, _, Load _)) <- accesses, isIncoming rm c, not (c `S.member` hiddenAt)
                                                           , isNothing (inLocal (c, n)) ])
          localBits = M.fromList [ (nm, n) | ((_, n), nm) <- M.toList locals ]
          stackArgs conv t o =
            [ Arg (Reg (slotArg c w) ww) (fromMaybe (withKnown ww (MemE (addr0 k))) (readLocal ww k))
            | (c, w) <- slotsOf t
            , Just (SomeW ww) <- [someW w], let k = stackBase rm conv o + c ]
          -- The stack arguments of a call: its callee's (for a call through
          -- a pointer, those of every function of the program, the widest at
          -- each offset: the program's check, linkOk's coversOwn, asks that
          -- they cover each one's). (The slots written next to the stack
          -- pointer were guessed so before: on ARM and x86 pushed registers,
          -- never an argument.)
          slotsOf = calleeSlots
          -- (a frame on the shared stack, the proved pass's: its calls'
          -- stack arguments and its results stay in memory, Link's; each
          -- callee's C parameters given from its slots there, and each
          -- return its results, printing only, as the raw frame's)
          withStk b = b { bStmts = map stkCall (bStmts b) }
          stkCall s = case s of
            Call t ks args res -> Call t ks (args ++ concat [ stackArgs ks (SomeExpr t) (signedAt k k') | Arg r k@(Const k') <- args, regName r == "@sp" ]) res
            _ -> s
          rewrite s = case s of
            Call t ks args res ->
              let extra = concat [ stackArgs ks (SomeExpr t) (signedAt k k')
                                 | Arg r k@(Const k') <- args, regName r == "@sp" ]
              in [mapStmtExprs toLocal (Call t ks (args ++ extra) res)]
            Store a v@(RegE x) | Just c <- slotOff a, (c, bitsW (widthOf v), regName x) `elem` hidden -> []
            Set x v@(MemE a)   | Just c <- slotOff a, (c, bitsW (widthOf v), regName x) `elem` hidden -> []
            Store a e | Just c <- slotOff a, Just ss <- writeLocal (toLocal e) c -> ss
            _ -> [mapStmtExprs toLocal s]
          toLocal :: Expr v -> Expr v
          toLocal = mapExpr (\e -> case e of
            MemE a | Just c <- slotOff a, Just v <- readLocal (widthOf e) c -> v
            _ -> e)
          -- (a result on the stack that is all of a variable is given to it)
          given (Call t c args res : Set v (RegE x) : ss)
            | Just res' <- intoVar v x res = given (Call t c args res' : ss)
          given (s : ss) = s : given ss
          given [] = []
          bs2 = [ b { bStmts = given (concatMap rewrite (bStmts b))
                    , bTerm  = mapTTerm toLocal (bTerm b) } | b <- bs1 ]
          -- Step 3a, the Agda's (formal/Anamorph/Flow/Frame/Slots.agda):
          -- where the frame is plain (no save hidden, no stack
          -- argument or result), its regions are the slots
          -- that overlap one another, each a variable where its cells (the
          -- ISA's address units, of unitBits) make a width; the Agda checks
          -- them and rewrites.
          -- (step 3c, the callee's side: an incoming slot is a region like
          -- any, its variable named as the parameter, `stk_c`, the bytes the
          -- caller left there at the start: the start relation, Link's)
          plain = not escaped
          -- (an incoming slot's variable named as a call names the slot,
          -- `stk.c`, so a call's argument is its value at the entry, Enter's
          -- ArgsIn; the printer writes it `stk_c`)
          -- (a frame whose address escapes: only what no C
          -- object holds, its saves and, where no address above sp0
          -- escapes, its incoming slots; the rest stays memory)
          -- (a frame of (2), on the shared stack: its saves only, which
          -- no function it calls reaches, the stack discipline's premise
          -- of a run of (2) over a stale set, Link.Top.RunC)
          regionsA = if reached then [ g | g <- regionsAll, saveOnly g ] else if escaped then [ g | g <- regionsAll, keepE g ] else regionsAll
          saveOnly g = AS.saveRg uA dA scA (rmOverlaps rm) savedNs (AT.MkFrameIO soA goA lsA deadA ownA) (toInteger entry) bsA g
          keepE g = AS.saveRg uA dA scA (rmOverlaps rm) savedNs (AT.MkFrameIO soA goA lsA deadA ownA) (toInteger entry) bsA g
                    || (isIncoming rm (AT.rgOff g) && not (AS.escAbove uA dA scA (rmOverlaps rm) (rmArgRegs rm) (toInteger entry) bsA))
          -- (the Agda's guard of those regions, the premise's meaning: escOk)
          savedNs = [ n | n <- M.keys (rmRegs rm), n `notElem` rmCallerSave rm || Just n == rmLinkReg rm
                        , not (rmVirtual rm n), Just n /= rmSP rm ]
          regionsAll = [ AT.MkRegion c w (if isIncoming rm c then stackArg (slotName rm c) else slotName rm c) | (c, e) <- components [ (c, c + unitsIn unitBits n) | (c, n, _) <- accesses ]
                                                       , Just w <- [lookup (e - c) cellWidths] ]
          -- the widths of whole cells, by their cells
          cellWidths = [ (toInteger (b `div` unitBits), w) | (b, w) <- [(8, AE.W8), (16, AE.W16), (32, AE.W32), (64, AE.W64)], b `mod` unitBits == 0 ]
          uA = toInteger unitBits
          dA = rmStackDown rm
          -- Step 3b: a save's slot is a region too (`local_c := r4`, and
          -- `r4 := local_c` before a return); the saved register is not
          -- live at a return (the caller's call rule keeps it: Link), so
          -- the Agda's dse, proved, drops the restore, then the save.
          hiddenNs  = S.fromList [ x | (_, _, x) <- hidden ]
          saveVars  = S.fromList [ AT.rgName g | g <- regionsA, any (\(c, _, _) -> c == AT.rgOff g) hidden ]
          cfgS      = (liveCfgA LiveCfg { lcRm = rm, lcSigs = [], lcAll = everything, lcAtRet = const (atReturn `S.difference` hiddenNs)
                                        , lcCallRd = const S.empty, lcResults = \_ _ -> [], lcUnit = unitBits })
                        { L.lcDrop = \r _ -> AE.regName r `S.member` (hiddenNs `S.union` regionNs) }
          -- (any region's variable: a dead write of one is dropped, a save's
          -- and a store that only made room alike)
          regionNs  = S.fromList (map AT.rgName regionsA)
          -- (the output the Agda's whole pass, framePassA: its steps 1 and 2
          -- give bsA again; step 3 and its dse where the check takes it)
          -- (a frame of (2), on the shared stack, given to step 3 with
          -- its saves as its only regions)
          -- (an escaped frame whose entry makes room with a store, `push
          -- {r3, lr}`, keeps it in memory: the Agda's step 3c, MemDse,
          -- drops it where the code overwrites it, proved)
          viaAgda = if AS.escOk uA dA scA (rmOverlaps rm) savedNs (rmArgRegs rm) (AT.MkFrameIO soA goA lsA deadA ownA) (toInteger entry) bsA regionsA && isJust (AS.slotsRewrite uA dA scA regionsA (AT.MkFrameIO soA goA lsA deadA ownA) bsA)
                    then Just (AF.framePassA uA dA cfgA cfgD cfgS scA (toInteger entry) (offsetsA offs) rsU (Just (regionsA, AT.MkFrameIO soA goA lsA deadA ownA)) (map blockU bs0))
                    else Nothing
          bsA = map blockU bs1A
          -- the regions dead at each block's start (step 3's link, 3): the
          -- least sets the Agda's check takes, by iterating its own step
          deadA = M.toList (deadFix (M.fromList [ (US.bStart b, []) | b <- bsA ]))
          deadFix m =
            let endOf b = foldl (AS.slotDead uA dA scA regionsA (AT.MkFrameIO soA goA lsA [] ownA)) (M.findWithDefault [] (US.bStart b) m) (US.bStmts b)
                m' = M.map (sort . nub) (M.unionWith (++) m (M.fromListWith (++) [ (a, endOf b) | b <- bsA, a <- US.succsOf (US.bTerm b) ]))
            in if m' == m then m else deadFix m'
          -- Step 3c: the slots each call's callee reads, at the caller's
          -- offsets, and the argument each is given as (stackArgs' list)
          -- (a frame on the shared stack keeps its calls' stack arguments
          -- and results, its own and what it leaves, in memory: its
          -- callees on the shared stack read them there, Link's coversOwn
          -- checks one that is not)
          soA t ks o = if onShared then [] else [ (stackBase rm (convB ks) o + c, AE.MkReg (stackArg (slotName rm c)) w)
                       | (c, n) <- slotsOf (exprB t)
                       , Just w <- [wA n] ]
          -- the results a call's callee leaves in the caller's slots, and
          -- this function's ('withResults')
          goA t ks o = if onShared then [] else [ (stackBase rm (convB ks) o + a, AE.MkReg (stackArg (slotName rm a)) w)
                       | (a, n) <- osLeaves (onStack (exprB t)), Just w <- [wA n] ]
          -- (its own slots: the stack arguments it reads, the results it leaves)
          ownA = if onShared then [] else [ (c, w) | (c, n) <- calleeSlots (SomeExpr (Const (fromIntegral entry) :: Expr 'W64)) ++ leaves, Just w <- [wA n] ]
          lsA = if onShared then [] else [ (c, AE.MkReg (stackArg (slotName rm c)) w) | (c, n) <- leaves, Just w <- [wA n] ]
          wA n = lookup n [(8, AE.W8), (16, AE.W16), (32, AE.W32), (64, AE.W64)]
          -- (a save's variable, its save and restores gone, is none)
          usedRegions us = [ g | g <- regionsA, AT.rgName g `S.notMember` saveVars
                                               || AT.rgName g `elem` map AE.regName (concatMap A.regsIn us) ]
          -- (a frame of (2) printed as the theorem keeps it, `--no-object-bounds`
          -- or a stack walker's caller: framePassA with no
          -- regions, its steps 1 and 2; no save hidden, no stack argument
          -- given, no premise that a pointer stays in its object)
          rawUs = AF.framePassA uA dA cfgA cfgD cfgS scA (toInteger entry) (offsetsA offs) rsU Nothing (map blockU bs0)
          -- (its callee-saved registers, those it saves, mirrored in globals
          -- `reg_<r>` at its entry, returns and calls, 'mirrorRegs': what it
          -- saves on the shared stack is its caller's value, as the machine's,
          -- for whatever reads the stack)
          kept1 = [ SomeReg x | Just b <- [entryB], Store _ (RegE x) <- bStmts b
                              , regName x `elem` [ n | (_, _, n, _) <- saves ], Just (regName x) /= rmLinkReg rm
                              , M.member (regName x) (rmRegs rm), not (isSp x) ]
          keptRs = [ r | (i, r@(SomeReg x)) <- zip [0 :: Int ..] kept1, regName x `notElem` [ regName y | SomeReg y <- take i kept1 ] ]
          glob x = Reg ("reg_" ++ regName x) (regW x)
          ins  = [ Set x (RegE (glob x)) | SomeReg x <- keptRs ]
          outs = [ Set (glob x) (RegE x) | SomeReg x <- keptRs ]
          around s = case s of { Call {} -> outs ++ [s] ++ ins; _ -> [s] }
          mirror b = b { bStmts = (if bStart b == entry then ins else []) ++ concatMap around (bStmts b)
                                  ++ (case bTerm b of { TTRet _ -> outs; _ -> [] }) }
      in if raw && reached
       then Frame (map (mirror . withResults) (blocksFrom bs1A rawUs)) [] M.empty M.empty [] atEntry
                  (Just "on the shared stack as the proved pass keeps it: no object bounds assumed") range [] True Nothing []
       else case viaAgda of
       Just us ->
         Frame ((if onShared then map (withStk . withResults) else id) (blocksFrom bs1A us)) (nub [ x | (_, _, x) <- hidden ])
               (M.fromList [ (AT.rgName g, fromInteger (uA * AS.bytesOf uA dA (AT.rgW g))) | g <- usedRegions us ])
               (M.fromList [ (AT.rgName g, AT.rgOff g) | g <- usedRegions us ])
               (if onShared then calleeSlots (SomeExpr (Const (fromIntegral entry) :: Expr 'W64)) else []) atEntry Nothing range [] escaped
               (Just (\pointed own isC2 -> AS.linkOk uA dA (callPushes rm . convB) pointed own isC2 regionsA (AT.MkFrameIO soA goA lsA deadA ownA) bsA, ownA, (regionsA, AT.MkFrameIO soA goA lsA deadA ownA, bsA))) []
       -- A plain function the Agda's check refuses (a slot read after a
       -- call that may have written it, step 3's link, 3) has no proved
       -- rewrite: its frame is the shared stack's, as an escaped one's
       -- (in pReached; here, the pass again as reached: not plain then).
       Nothing | plain ->
        (framePassR shared True False raw rets rm unitBits onStack leaves entry bs0)
          { frNote = Just "the frame's slots fail the proved check: kept as memory" }
       Nothing ->
        Frame bs2 (nub [ x | (_, _, x) <- hidden ]) localBits
               (M.fromList [ (nm, c) | ((c, _), nm) <- M.toList locals ])
               stackRead
               atEntry
               (if escaped then Just "frame address escapes: stack slots kept as memory" else Nothing)
               range [] escaped Nothing []

    -- The code without the stores of registers that only make room in the
    -- frame (@push {r3, lr}@): all of the slot is written again before
    -- anything can read it. Where slots are variables that is seen anyway;
    -- in a frame kept as memory the store would be a use of the register,
    -- which makes it a parameter. @out@: the frame's address may be known
    -- elsewhere.
    onlyRoom out (s : ss) = case s of
      Store a e@(RegE _) | Just c <- slotOff a, not (isIncoming rm c), overwritten out (unitsOf (c, bitsW (widthOf e))) ss -> onlyRoom out ss
      _ -> s : onlyRoom (out || escapes s) ss
    onlyRoom _ [] = []
    overwritten _ left _ | S.null left = True
    overwritten _ _ [] = False
    overwritten out left (s : ss)
      | readsIt   = False
      | otherwise = overwritten out' (left S.\\ written) ss
      where
        out' = out || escapes s
        touches = any (\x -> not (S.disjoint left (unitsOf x)))
        readsIt = case s of
          Todo{} -> True
          Call (Const _) conv args _ -> out' || or
            [ touches [ (stackBase rm conv (signedAt k k') + c, n) | (c, n) <- calleeSlots (callee s) ] | Arg r k@(Const k') <- args, regName r == regName atSp ]
            || touches loads
          Call{} -> True
          _ -> touches loads || out' && elsewhere
        loads = [ (c, bitsW (widthOf m)) | SomeExpr e <- stmtExprs s, SomeExpr m@(MemE a) <- subExprs e, Just c <- [slotOff a] ]
        elsewhere = or [ True | SomeExpr e <- stmtExprs s, SomeExpr (MemE a) <- subExprs e, isNothing (slotOff a) ]
        written = case s of
          Store a e | Just c <- slotOff a -> unitsOf (c, bitsW (widthOf e))
          _ -> S.empty
    callee s = case s of { Call t _ _ _ -> SomeExpr t; _ -> SomeExpr (Const 0 :: Expr 'W64) }
    unitsOf (c, n) = S.fromList [c .. c + unitsIn unitBits n - 1]

    -- Results on the stack, said as accesses to it: a call gives them to
    -- variables that are stored there, and a return loads them.
    withResults b = b { bStmts = concatMap results (bStmts b), bTerm = returning (bTerm b) }
      where
        gotName a n = "got" ++ map (\ch -> if ch == '.' then '_' else ch) (drop 3 (slotArg a n))
        results s = case s of
          Call t c args res | o : _ <- [ signedAt k k' | Arg r k@(Const k') <- args, regName r == "@sp" ] ->
            let got = leftBy (SomeExpr t)
            in Call t c args (res ++ [ Res (Reg (slotArg a n) w) (Reg (gotName a n) w) | (a, n) <- got, Just (SomeW w) <- [someW n] ])
               : [ withKnown w (Store (addr0 (stackBase rm c o + a)) (RegE (Reg (gotName a n) w))) | (a, n) <- got, Just (SomeW w) <- [someW n] ]
          _ -> [s]
        returning t = case t of
          TTRet as -> TTRet (as ++ [ Arg (Reg (slotArg c n) w) (withKnown w (MemE (addr0 c))) | (c, n) <- leaves, Just (SomeW w) <- [someW n] ])
          _ -> t

    -- a result's temporary replaced by the variable it is copied to
    intoVar :: Reg v -> Reg u -> [Res] -> Maybe [Res]
    intoVar v x res
      | regName x `elem` [ regName y | Res _ y <- res ], take 3 (regName x) == "got" =
          mapM (\r@(Res m y) -> if regName y /= regName x then Just r else (\Refl -> Res m v) <$> testEquality (regW v) (regW y)) res
      | otherwise = Nothing

    writtenBefore i ss = [ regName r | Set r _ <- take i ss ]

    accs blk i s = case s of
      -- (a store through an address read from the frame reads that slot)
      Store a e -> [ (c, bitsW (widthOf e), (blk, i, Stored i)) | Just c <- [slotOff a] ]
                   ++ (if isJust (slotOff a) then [] else loads a) ++ loads e
      Set y v@(MemE a) | Just c <- slotOff a -> [(c, bitsW (widthOf v), (blk, i, Load (Just (regName y))))]
      _ -> concat [ loads e | SomeExpr e <- stmtExprs s ]
      where loads :: Expr v -> [(Integer, Int, (Word64, Int, Access))]
            loads e = [ (c, bitsW (widthOf m), (blk, i, Load Nothing))
                      | SomeExpr m@(MemE a) <- subExprs e, Just c <- [slotOff a] ]

    escapes s = case s of
      -- flags (sub sp, #n sets them) only feed conditions
      Set r _ | rmVirtual rm (regName r) -> False
      Store a e | isJust (slotOff a) -> exprEscapes e
      _ -> or [ exprEscapes e | SomeExpr e <- stmtExprs s ]

    -- the frame's address is used other than to access a slot
    exprEscapes :: Expr v -> Bool
    exprEscapes e = case e of
      MemE a | isJust (slotOff a) -> False
      RegE r -> regName r == "sp0"
      _ -> or [ exprEscapes x | SomeExpr x <- children e ]

-- | Whether the frame's address escapes other than as the address of one
-- of its own locals (sp0 + c, c on the locals' side of sp0, past the home
-- area): a pointer that may reach its incoming arguments or return
-- address (`va_start`, the address of a stack parameter, sp0 itself
-- growing down, or arithmetic not known). Under the premise "a pointer
-- stays in its object", only such a frame needs its
-- callers' slots in the shared stack. The home area: the argument
-- registers the entry block stores next to sp0, the varargs layout
-- (AAPCS), one object with the incoming slots (`va_arg` walks from one
-- into the other); taken here of every such store, a superset of the
-- Agda's (Slots.agda's homeEdge), so a frame it seeds is one the Agda's
-- escAbove keeps the incoming slots of in memory too.
argEscapes :: RegModel -> Int -> Word64 -> Frame -> Bool
argEscapes rm unitBits entry fr = any st (concatMap bStmts bs) || or [ ex e | b <- bs, SomeExpr e <- ttermExprs (bTerm b) ]
  where
    bs = frAtEntry fr
    down = rmStackDown rm
    local c = if down then c < home else c >= home
    homes = [ (c, unitsIn unitBits (bitsW (widthOf v)))
            | b <- bs, bStart b == entry, Store a v@(RegE r) <- bStmts b, regName r `elem` rmArgRegs rm, Just c <- [slotOff a] ]
    home = grow homes (0 :: Integer)
    grow hs h = case [ if down then c else c + n | (c, n) <- hs, (if down then c + n else c) == h ] of
      h' : _ -> grow hs h'  -- (each step past one slot: n >= 1)
      [] -> h
    st s = case s of
      Set r _ | rmVirtual rm (regName r) -> False
      Store a e | isJust (slotOff a) -> ex e
      _ -> or [ ex e | SomeExpr e <- stmtExprs s ]
    ex :: Expr v -> Bool
    ex e = case e of
      MemE a | isJust (slotOff a) -> False
      _ | Just c <- slotOff e, local c -> False
      RegE r -> regName r == "sp0"
      _ -> or [ ex x | SomeExpr x <- children e ]

-- | Intervals that overlap, joined: each (start, end) of a group.
components :: [(Integer, Integer)] -> [(Integer, Integer)]
components = reverse . foldl join [] . sortOn fst . nub
  where
    -- (left to right, by start: an access that spans several later ones
    -- takes them all, not only the first: [-8,-4) with [-8,-7), [-7,-6))
    join ((a, b) : done) (c, d) | c < b = (a, max b d) : done
    join done x = x : done

-- | The pseudo-register a call carries its stack depth in, until the frame
-- pass turns that into the call's stack arguments.
atSp :: Reg 'W64
atSp = Reg "@sp" SW64

-- | sp0 + k as a 64-bit address (for a stack argument read from memory: the
-- lowering reads only the address bits).
atSp0 :: Integer -> Expr 'W64
atSp0 k = simplifyT (Bin Add (RegE (Reg "sp0" SW64)) (cnst k))

-- | An expression at a width it is known to have.
coerceW :: SW v -> Expr u -> Maybe (Expr v)
coerceW v e = case testEquality v (widthOf e) of
  Just Refl -> Just e
  Nothing -> Nothing

-- | The callee's entry stack pointer, for a call made at @sp0 + o@: the call
-- pushed its return address.
-- | The shared stack's pointer set to a callee's entry stack pointer, an
-- offset from the caller's.
stackSpAt :: Integer -> String
stackSpAt k = "stack_sp = sp0 " ++ (if k < 0 then "- 0x" else "+ 0x") ++ showHex (abs k) ""

-- | A call's `@sp` argument (step 1's: the callee's entry stack pointer is
-- sp0 plus it) as printed: dropped, and where the function tells its
-- callees their stack pointer (on the shared stack) a
-- `stack_sp` line before the call, and one putting it back as found before
-- a return (for a caller that does not tell, one not decompiled). Flow
-- keeps `@sp`: the semantics reads it (`depthOf`), so this is the
-- printer's, after the passes.
spPrinted :: Bool -> RegModel -> TBlock -> TBlock
spPrinted tells rm b = b { bStmts = concatMap st (bStmts b) ++ back (bTerm b) }
  where
    st s = case s of
      Call t ks args res ->
        [ Intrinsic (stackSpAt (stackBase rm ks (signedAt k k'))) | tells, Arg r k@(Const k') <- args, regName r == "@sp" ]
        ++ [Call t ks [ a | a@(Arg r _) <- args, regName r /= "@sp" ] res]
      _ -> [s]
    back t = case t of { TTRet _ | tells -> [Intrinsic "stack_sp = sp0"]; _ -> [] }

stackBase :: RegModel -> Conv -> Integer -> Integer
stackBase rm conv o = if rmStackDown rm then o - callPushes rm conv else o + callPushes rm conv

-- | Is this offset from the entry stack pointer among the stack arguments?
-- Growing up, every cell below sp0 may be (the C28x's FFC pushes nothing,
-- its argument next to the stack pointer: the proved check's split, its
-- `localAt`, and each caller's slots then say whether a call passes it;
-- the push's cells no caller covers). Growing down, past the push (every
-- such target's calls push the convention's).
isIncoming :: RegModel -> Integer -> Bool
isIncoming rm c = if rmStackDown rm then c >= rmCallPush rm else c < 0

-- | The results functions return in the slots their stack arguments came in,
-- of the code of each ('frAtEntry'): a slot the function writes and a caller
-- reads after the call, before writing it. (By the calling conventions such
-- a slot is the callee's, so compiled code never does.)
stackResults :: RegModel -> Int -> M.Map Word64 [TBlock] -> M.Map Word64 [(Integer, Int)]
stackResults rm unitBits code
  | M.null written = M.empty
  | otherwise      = M.mapMaybeWithKey wanted written
  where
    written = M.filter (not . null) (M.map (\bs -> outermost (nub [ x | b <- bs, Store a e <- bStmts b, Just c <- [slotOff a], isIncoming rm c
                                                                      , let x = (c, bitsW (widthOf e)) ])) code)
    outermost xs = [ x | x <- xs, not (any (\y -> y /= x && S.isSubsetOf (units x) (units y)) xs) ]
    units (c, n) = S.fromList [c .. c + unitsIn unitBits n - 1]
    wanted g xs = case [ x | x <- xs, not (S.null (S.intersection (units x) (M.findWithDefault S.empty g readBack))) ] of { [] -> Nothing; ys -> Just ys }
    -- of each function, the units some caller reads
    readBack = M.fromListWith S.union
      [ (g, S.map (subtract base) (after byS (S.map (+ base) (S.unions (map units xs))) b rest))
      | bs <- M.elems code, let byS = M.fromList [ (bStart b, b) | b <- bs ], b <- bs
      , Call (Const g') c args _ : rest <- tails (bStmts b), let g = fromInteger g', Just xs <- [M.lookup g written]
      , o : _ <- [[ signedAt k k' | Arg r k@(Const k') <- args, regName r == regName atSp ]], let base = stackBase rm c o ]
    after byS held0 b0 rest0 = go S.empty [(held0, rest0, bTerm b0)]
      where
        go _ [] = S.empty
        go seen ((held, ss, t) : work) =
          let (found, left) = foldl through (S.empty, held) ss
              next = [ (s, left) | not (S.null left), s <- succsOf t, (s, left) `S.notMember` seen ]
              atEnd = S.intersection left (loads (ttermExprs t))
          in S.unions [found, atEnd, go (foldr S.insert seen next) ([ (h, bStmts b, bTerm b) | (s, h) <- next, Just b <- [M.lookup s byS] ] ++ work)]
        through (found, held) s = (S.union found (S.intersection held (loads (stmtExprs s))), held S.\\ case s of
          Store a e | Just c <- slotOff a -> units (c, bitsW (widthOf e))
          _ -> S.empty)
    loads es = S.unions [ units (c, bitsW (widthOf m)) | SomeExpr e <- es, SomeExpr m@(MemE a) <- subExprs e, Just c <- [slotOff a] ]

data Access = Stored Int | Load (Maybe String)
  deriving (Eq)

termRegs :: TTerm -> [String]
termRegs t = concat [ map someName (regsOf e) | SomeExpr e <- ttermExprs t ]
