-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Whole-image facts the per-function decompiler needs: which addresses
-- are functions, each function's parameters, and whether its callers use
-- a return value.
--
--  * Functions: a sweep decodes at every aligned address of the image and
--    keeps direct call targets. A sweep also decodes data and, on a
--    byte-aligned CPU, instructions at misaligned offsets, so spurious
--    targets exist, and one inside a real function would turn that
--    function's own jump to it into a "tail call" (dropping code). So the
--    functions are: the roots (requested entries, code pointers), closed
--    under calls in code lifted from them by recursive descent; plus the
--    target of each swept call that is not a misaligned decode inside that
--    known code.
--  * Parameters (callee side): the argument registers live on entry,
--    where a call inside reads its callee's parameters. Iterated over the
--    call graph to a fixpoint.
--  * Return values (caller side): a return register counts when some
--    caller reads it after the call before overwriting it. A function
--    whose callers are not all known (an interrupt handler, or one whose
--    address is taken) may also return what it leaves in the first result
--    register. 'sigRets' is the one answer: the function's own C and every
--    call to it use that.
module Disasm.Decompile.Program
  ( Program(..)
  , Sig(..)
  , sigOf
  , callersOf
  , pShared
  , Bounds(..)
  , objectBounds
  , asUsual
  , buildProgram
  , buildProgramB
  , progFails
  , progSigsU
  , slotTables
  , slotTableOf
  , paramsOf
  ) where

import qualified Anamorph.Flow.Frame.Slots as AS (outTargets, progSlotsOk, reachedOk)
import qualified Anamorph.Flow.Frame.Slots.Room as AR (frameTab, progRoomOk)
import qualified Anamorph.Flow.Frame.Slots.Widths as AW
  ( regionsVersion
  , retsIn
  , retsPlainIn
  , sigsIn
  )
import qualified Anamorph.Flow.Model.Cfg as AC (modelNames)
import           Anamorph.Flow.Target (isSlot)
import qualified Anamorph.IR.Expr as UE (Reg)
import           Data.Bits ((.|.))
import           Data.List (nub, sortOn)
import qualified Data.Map.Lazy as ML
import qualified Data.Map.Strict as M
import           Data.Maybe (isJust, isNothing, listToMaybe)
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed, WordAddressed)
  , Endian(BigEndian, LittleEndian)
  , Image(imgRead)
  , Instruction(insnUnits)
  , Isa(isaAlign, isaEndian, isaEntries, isaUnit)
  , Semantics
  , everyUnits
  , inImage
  , isUnknown
  , semLift
  , semRegs
  , unitAt
  )
import           Disasm.Decompile.Bridge (blockU, convB, regU)
import           Disasm.Decompile.CFG
  ( BlockOf(bStart, bStmts, bTerm)
  , CfgStmt(succsOf)
  , TBlock
  , TTerm(TTRet)
  , liftFunction
  )
import           Disasm.Decompile.Flow
  ( LiveCfg(LiveCfg, lcAll, lcAtRet, lcCallRd, lcResults, lcRm, lcSigs, lcUnit)
  , annotateCalls
  , askedAfterCalls
  , askedAtEntry
  , dse
  , expandLive
  , liveAfterCalls
  , liveIn
  , liveness
  , modelCfgA
  , predMap
  , someRegOf
  , stmtNames
  , termRegs
  )
import           Disasm.Decompile.Frame
  ( Frame
        ( frAtEntry, frBlocks, frBlocksU, frEscaped, frIncoming, frLocals, frRewritten,
          frSlotCheck, frSlots )
  , OnStack(OnStack)
  , argEscapes
  , framePass
  , slotName
  , stackArg
  , stackResults
  )
import           Disasm.Decompile.Propagate (propagateAll)
import           Disasm.Decompile.Tables (functionCode)
import           Disasm.Decompile.Webs (pointerParams)
import           Disasm.IR
  ( Handler(hdReturn, hdVector)
  , RegModel
        ( rmAddrBits, rmArgOrder, rmArgRegs, rmCallerSave, rmCodeBits, rmCodePtr, rmFloatReg,
          rmHandler, rmLinkReg, rmModes, rmModesAtCalls, rmPair, rmRareRets, rmRegs, rmRetRegs,
          rmSP, rmStackDown, rmUnlifted, rmVirtual )
  , byLink
  , callClobbers
  , callPushes
  , pairSecond
  , rmIO
  , rmOverlaps
  , rmParts
  , rmSplit
  , unitsIn
  , usualArgs
  )
import           Disasm.IR.Typed
  ( Arg(Arg)
  , Conv(Own, Std)
  , Expr(Const, RegE)
  , Reads(ReadsAny, ReadsRegs)
  , Reg(regName)
  , SomeExpr(SomeExpr)
  , SomeReg(SomeReg)
  , Stmt(Call, Comment, Goto, Intrinsic, Ret, Set, Store, Todo)
  , regsOf
  , someBits
  , someName
  )

-- | The functions of an image, each with its signature: what its callers
-- and its own text agree on (its C header, every call's arguments, keeps
-- and results).
data Program = Program
  { pFuncs :: S.Set Word64
  , pSigs  :: M.Map Word64 Sig
  , pCalls :: M.Map Word64 [Word64]   -- ^ the functions each calls by their address
  , pKept  :: M.Map Word64 [String]   -- ^ caller-save registers that a caller in code
                                      --   no known function contains reads after
                                      --   calling it, as they were: it leaves them alone
  , pHelpers :: S.Set Word64          -- ^ the helpers with a convention of their own
                                      --   (C28x FFC) that change no register but those
                                      --   the usual one lets them: a call of one reads
                                      --   its parameters, not every register
                                      --   ('asUsual')
  , pReached :: S.Set Word64          -- ^ the functions whose frame is reached from
                                      --   outside it: its address escapes, or a
                                      --   callee's does (whose stack pointer is made
                                      --   of its own). Their frames are on the shared
                                      --   stack, laid out as the machine's
  , pWhy :: M.Map Word64 String       -- ^ for each of pReached, why (its comment)
  , pRaw :: S.Set Word64              -- ^ those of pReached printed as the theorem
                                      --   keeps them: no premise that a pointer
                                      --   stays in its object ('Bounds')
  , pPassesInMemory :: S.Set Word64   -- ^ the functions that call, or may call through
                                      --   a pointer, one that an address of its incoming
                                      --   arguments escapes from (`va_arg`): what they
                                      --   pass it on the stack is in their frame only,
                                      --   not among the call's C arguments
  } deriving (Eq, Read, Show)

-- | Whether a pointer into a frame is taken to stay in its object (the
-- default, an ABI premise in formal/TRUSTED.md), and the
-- stack walkers (functions that read frames not their own: unwinders,
-- @backtrace@, context switches), whose callers break it.
data Bounds = Bounds
  { bdStrict  :: Bool              -- ^ @--no-object-bounds@: no frame whose address
                                   --   escapes is taken by step 3; it and its callers
                                   --   are on the shared stack, as the theorem keeps them
  , bdWalkers :: S.Set Word64      -- ^ the stack walkers, by address
  } deriving (Eq, Show)

-- | The default: the premise, no walker known.
objectBounds :: Bounds
objectBounds = Bounds False S.empty

data Sig = Sig
  { sigParams   :: [String]        -- ^ argument registers, in order
  , sigStack    :: [(Integer, Int)] -- ^ stack arguments it reads: offsets from
                                   --   its entry stack pointer, sizes in bits
  , sigRets     :: [String]        -- ^ result registers
  , sigLeft     :: [(Integer, Int)] -- ^ results on the stack, as 'sigStack'
  , sigCalled   :: Bool            -- ^ whether anything calls it directly (else the
                                   --   results are a guess)
  , sigClobbers :: [String]        -- ^ the caller-save registers a call may change
                                   --   (as 'callClobbers' gives them)
  , sigLeaves   :: [(String, Integer)] -- ^ mode registers (the data page) it always
                                   --   returns with one constant in. A compiler that
                                   --   sees both functions does not set them again
  , sigPointers :: [String]        -- ^ the parameters memory is accessed at
  , sigHandler  :: Bool            -- ^ an interrupt handler ('rmHandler')
  } deriving (Eq, Read, Show)

-- | Which reads count when looking for parameters and results: those an
-- instruction makes, or also those that code which is not lifted, and
-- callers that are not known, might make.
data Evidence = Seen | Possible

-- | A function's signature, if it is one of the program's.
-- | The signatures as the semantics reads them (the configuration's,
-- propagation's): each function's parameter registers.
progSigsU :: RegModel -> Program -> [(Integer, [UE.Reg])]
progSigsU rm prog = [ (toInteger g, [ regU r | n <- sigParams sg, SomeReg r <- [someRegOf rm n] ]) | (g, sg) <- M.toList (pSigs prog) ]

-- | The slots each function's code may name, with their widths in bits
-- (the Agda's table, Frame/Slots/Room.agda): its own stack arguments and
-- results, and its callees'; and a call's depth argument, `@sp`, of 64
-- bits (Frame/Sp.agda's atSpArg). Data, not trusted: Decompile.hs checks each
-- function's versions against it (slotsAt), the program check the calls
-- of the functions of (1) (progRoomOk).
slotTables :: RegModel -> Program -> (Word64 -> Frame) -> [(Integer, [(String, Integer)])]
slotTables rm prog frameOf = [ (toInteger g, slotTableOf rm prog g (frameOf g)) | g <- S.toList (pFuncs prog) ]

-- | A function's table of its slots' widths (untrusted data:
-- Frame/Slots/Room.agda checks the function's versions against it, and
-- the program's calls): the stack pointer's, each slot the frame's
-- versions name at its width ('AR.frameTab', a call through a pointer's
-- too), and the slots of its own and its callees' signatures.
slotTableOf :: RegModel -> Program -> Word64 -> Frame -> [(String, Integer)]
slotTableOf rm prog g fr = ("@sp", 64) : nub (AR.frameTab machs vs ++ concatMap slotsOf (g : M.findWithDefault [] g (pCalls prog)))
  where
    slotsOf h = [ (n, toInteger b) | Just s <- [sigOf prog h], (c, b) <- sigStack s ++ sigLeft s, let n = stackArg (slotName rm c), isSlot n ]
    vs = AW.regionsVersion (maybe [] (\(_, _, (gs, _, _)) -> gs) (frSlotCheck fr)) : frRewritten fr : map (map blockU) [frAtEntry fr, frBlocks fr]
    machs = [ regU r | SomeReg r <- M.elems (rmRegs rm) ]

sigOf :: Program -> Word64 -> Maybe Sig
sigOf p f = M.lookup f (pSigs p)

-- | The program's stack is the shared stack.
pShared :: Program -> Bool
pShared = not . S.null . pReached

-- | The functions that call this one by its address.
callersOf :: Program -> Word64 -> [Word64]
callersOf p f = [ c | (c, gs) <- M.toList (pCalls p), f `elem` gs, c /= f ]

-- | The names no region of (1) may have (the Agda's check, step 3's
-- link): the register model's, and the convention's registers.
checkNames :: RegModel -> Int -> [String]
checkNames rm unitBits = AC.modelNames (modelCfgA rm unitBits) ++ maybe [] pure (rmSP rm) ++ maybe [] pure (rmLinkReg rm)
                         ++ rmModes rm ++ map fst (rmModesAtCalls rm)

-- | The program's check (the Agda's progSlotsOk, the theorem's okP) of
-- the functions as they are printed: each function's code after
-- framePass's first two steps ('frBlocksU', the theorem's third version)
-- and, where step 3 takes its frame (not reached), its regions and lists.
-- Which parts of it fail (none: it passes), for the comment of a frame put
-- on the shared stack because of it.
progFails :: Isa -> Semantics -> Program -> (Word64 -> Frame) -> [String]
progFails isa sem prog frameOf =
  [ "the calls' slots" | not (AS.progSlotsOk (toInteger unitBits) (rmStackDown rm) (callPushes rm . convB) (checkNames rm unitBits) fs) ]
    ++ [ "the room of the frames" | not (AR.progRoomOk (toInteger unitBits) (rmStackDown rm) (slotTables rm prog frameOf) fs) ]
    ++ [ "the signatures' registers" | not (AW.sigsIn ns (progSigsU rm prog)) ]
    ++ [ "the results' registers" | not (AW.retsIn ns rets) ]
    ++ [ "results in the stack pointer" | not (AW.retsPlainIn (maybe [] (rmOverlaps rm) (rmSP rm)) rets) ]
  where
    ns = checkNames rm unitBits
    fs = [ fn f | f <- S.toList (pFuncs prog) ]
    rets = [ maybe [] sigRets (sigOf prog f) | f <- S.toList (pFuncs prog) ]
    rm = semRegs sem
    unitBits = case isaUnit isa of { ByteAddressed -> 8; WordAddressed n -> n }
    fn f = let fr = frameOf f
           in (toInteger f, (frBlocksU fr, case frSlotCheck fr of
                                             Just (_, _, (gs, so, _)) | f `S.notMember` pReached prog -> Just (gs, so)
                                             _ -> Nothing))

buildProgram :: Isa -> Semantics -> Image -> [Word64] -> Program
buildProgram = buildProgramB objectBounds

-- | The functions called with a convention of their own of which all code is
-- known and writes no register that the usual convention keeps, nor does what
-- they call (the greatest solution: of the functions that call each other,
-- all or none).
helpersOf :: RegModel -> M.Map Word64 [TBlock] -> S.Set Word64
helpersOf rm code = go (S.fromList [ g | (Own _, Just g) <- concatMap callsOf (M.elems code), g `M.member` code ])
  where
    go hs = let hs' = S.filter (\h -> maybe False (all (fine hs) . concatMap bStmts) (M.lookup h code)) hs in if hs' == hs then hs else go hs'
    fine hs s = case s of
      Set r _ -> all (\n -> n `elem` rmCallerSave rm || M.notMember n (rmRegs rm) || rmVirtual rm n || Just n == rmSP rm) (rmParts rm (regName r))
      Call t c _ _ | Const g <- t -> case c of { Own _ -> fromInteger g `S.member` hs; Std _ -> fromInteger g `M.member` code }
                   | otherwise -> False
      Todo{} -> False
      _ -> True
    callsOf bs = [ (c, case t of { Const g -> Just (fromInteger g); _ -> Nothing }) | b <- bs, Call t c _ _ <- bStmts b ]

-- | A function's code, with its calls of such helpers ordinary ones.
asUsual :: S.Set Word64 -> [TBlock] -> [TBlock]
asUsual helpers = map (\b -> b { bStmts = map usual (bStmts b) })
  where
    usual s = case s of
      Call t@(Const g) (Own ks) as rs | fromInteger g `S.member` helpers -> Call t (Std (byLink : ks)) as rs
      _ -> s

-- | 'buildProgram' with the premise of object bounds given.
buildProgramB :: Bounds -> Isa -> Semantics -> Image -> [Word64] -> Program
buildProgramB bounds isa sem img extra = Program funcs sigs (M.map (filter (`S.member` funcs)) calls) keptRegs helpers reached why raw inMemory
  where
    inMemory = let walked = S.fromList [ f | f <- M.keys blocksOf, argEscapes rm unitBits f (framedAt f) ]
               in S.fromList [ f | (f, gs) <- M.toList calls, any (`S.member` walked) gs ]
                    `S.union` S.fromList [ f | f <- M.keys blocksOf, any (`S.member` walked) (outsOf f) ]
                    `S.union` (if any (`S.member` walked) (S.toList pointedTo) then indirect else S.empty)
    -- (printed as the theorem keeps them: with --no-object-bounds every
    -- frame of the shared stack, else a stack walker's callers)
    raw = if bdStrict bounds then reached else S.filter walks reached
    walks f = any (`S.member` bdWalkers bounds) (M.findWithDefault [] f calls)
    -- (a frame whose address escapes seeds the closure where the premise
    -- does not hold: --no-object-bounds, or its function calls a walker)
    noBounds f = walks f || (bdStrict bounds && frEscaped (framedAt f))
    -- (seeded by the program's own functions, those it prints: a function
    -- only found by the analysis is outside the output program, an
    -- external call at the convention's boundary, whatever its frame)
    -- closed under callers, by address or through a pointer (a call
    -- through one may reach any function whose address is taken: step 3's
    -- link, 4), and checked so by the Agda (if not, every frame is the
    -- shared stack's)
    -- (seeded too by a function whose calls' slots fail the program's
    -- check: a callee's own slots not among those it passes and takes back,
    -- step 3's link; checked again of the functions left, every frame the
    -- shared stack's if not)
    -- (and by a function that jumps out, a tail call, and its targets:
    -- step 3's link, only of (2) to (2); outOk in the check)
    -- (a frame whose address escapes is a seed only where an address of
    -- its incoming arguments does, `va_start` or `&param`: under the
    -- premise that a pointer stays in its object no other
    -- reaches its callers' frames, and step 3 takes such a frame, its
    -- saves and incoming slots its only regions)
    closure = let r0 = grow (S.union (S.fromList [ f | f <- M.keys blocksOf, f `elem` extra
                                                     , argEscapes rm unitBits f (framedAt f) || not (slotsOkAt ownAll noCheck f) || noBounds f ])
                                     (S.fromList [ f | f <- M.keys blocksOf, not (null (outsOf f)) ]))
                  ownIn r' e = if fromInteger e `S.member` r' then [] else ownAll e
                  inR r' e = fromInteger e `S.member` r' || noCheck e
                  -- (to a fixpoint: a function whose check fails against
                  -- those reached so far is reached too, and its callers)
                  fixR r' = let r'' = grow (S.unions [ r', S.fromList [ f | f <- M.keys blocksOf, f `S.notMember` r'
                                                                          , not (slotsOkAt (ownIn r') (inR r') f) || ownCalled2 r' f ]
                                                     , S.fromList [ t | f <- S.toList r', t <- outsOf f, t `M.member` blocksOf ] ])
                            in if r'' == r' then r' else fixR r''
              in fixR r0
    reached = let r = closure
              in if AS.reachedOk (toInteger unitBits) (rmStackDown rm) [ (toInteger f, map toInteger gs) | (f, gs) <- M.toList calls ] (map toInteger (S.toList indirect))
                                 (map toInteger (S.toList pointedTo)) (map toInteger (S.toList r))
                    && AS.progSlotsOk (toInteger unitBits) (rmStackDown rm) (callPushes rm . convB) modelNs [ progFn r f | f <- M.keys blocksOf ]
                   then r else M.keysSet blocksOf
    -- why each function is on the shared stack, for its comment: the first
    -- reason of the closure's that holds
    why = M.fromList [ (f, reason f) | f <- S.toList reached ]
    reason f
      | reached /= closure = "the program's check of the closure failed"
      | f `elem` extra && argEscapes rm unitBits f (framedAt f) = "an address of its incoming arguments escapes"
      | f `elem` extra && not (slotsOkAt ownAll noCheck f) = "its stack slots fail the check"
      | f `elem` extra && walks f = "it calls a stack walker"
      | f `elem` extra && noBounds f = "its frame's address escapes (no object bounds assumed)"
      | not (null (outsOf f)) = "it jumps out of itself"
      | any (`S.member` reached) (M.findWithDefault [] f calls) = "it calls a function on the shared stack"
      | ownCalled2 reached f = "one on the shared stack calls it with stack slots"
      | otherwise = "its calls' slots fail the check, or it calls through a pointer"
    -- a function with slots of its own (stack arguments it reads, results
    -- it leaves) called by one of (2), or by one through a pointer: of (2)
    -- too (step 3's link, D10: such a caller passes no slot and reads what
    -- the callee leaves in memory)
    ownCalled2 r' f = not (null (ownAll (toInteger f)))
                      && (any (two r') [ g | (g, gs) <- M.toList calls, f `elem` gs ] || any (two r') (S.toList indirect))
    two r' g = g `S.member` r' || noCheck (toInteger g)
    -- (a call through a pointer may reach any function of the program:
    -- pointedTo is the analysis's, not trusted here)
    slotsOkAt own isC2 f = maybe True (\(chk, _, _) -> chk (map toInteger (M.keys blocksOf)) own isC2) (frSlotCheck (framedAt f))
    -- a function of the program the proved rewrite does not take (of (2)
    -- whatever the closure: a call through a pointer passes it no slot)
    noCheck e = case justKey (fromInteger e) of
      Just f -> isNothing (frSlotCheck (framedAt f))
      Nothing -> False
    ownAll e = maybe [] (\(_, o, _) -> o) (frSlotCheck =<< fmap framedAt (justKey (fromInteger e)))
    -- the names no region of (1) may have (the Agda's check, step 3's
    -- link): the register model's, and the convention's registers
    modelNs = checkNames rm unitBits
    -- the program's check (the Agda's, progSlotsOk) of a choice: each
    -- function's blocks, and its regions and lists if of (1)
    progFn r f = let fr = framedAt f
                 in case frSlotCheck fr of
                      Just (_, _, (gs, so, bsA)) -> (toInteger f, (bsA, if f `S.member` r then Nothing else Just (gs, so)))
                      Nothing -> (toInteger f, (frBlocksU fr, Nothing))
    justKey f = if f `M.member` blocksOf then Just f else Nothing
    -- where a function's run jumps out to (the check's blocks)
    outsOf f = [ fromInteger t :: Word64 | t <- AS.outTargets (toInteger unitBits) (rmStackDown rm) (toInteger f) (fst (snd (progFn S.empty f))) ]
    grow r = let r' = S.unions [ r, S.fromList [ f | (f, gs) <- M.toList calls, any (`S.member` r) gs ]
                               , if any (`S.member` r) pointedTo then indirect else S.empty ]
             in if r' == r then r else grow r'
    -- the functions that call through a pointer
    indirect = S.fromList [ f | (f, bs) <- M.toList blocksOf, or [ True | b <- bs, Call t _ _ _ <- bStmts b, notConst t ] ]
    notConst :: Expr w -> Bool
    notConst e = case e of { Const _ -> False; _ -> True }
    -- what a caller reads after a call that the callee does not change, at
    -- the calls in code no known function contains (code only reached
    -- through a pointer, say): such a caller is not printed, so the check of
    -- the known callers ('joined', by their whole liveness) never sees it,
    -- and its code stays as it is. Only reads seen, not guesses.
    keptRegs = M.filter (not . null) (M.mapWithKey (\f us -> [ r | r <- S.toList us, r `elem` rmCallerSave rm, r `notElem` modes, leftAlone f r ])
                 (M.fromListWith S.union [ (t, usedAfter Seen (readOnes (fst tk)) t after) | (after, t) <- sites ]))
    leftAlone f r = maybe False (\cs -> not (any (`elem` cs) (rmOverlaps rm r))) (M.lookup f clobbers)
    modes = rmModes rm ++ map fst (rmModesAtCalls rm)
    sigs = M.fromList [ (f, Sig (M.findWithDefault [] f params) (M.findWithDefault [] f stackSlots)
                                (results f) (M.findWithDefault [] f onStack) (f `M.member` rets) (M.findWithDefault [] f clobbers) (leavesOf f)
                                (S.toList (M.findWithDefault S.empty f pointersIn)) (handler f))
                      | f <- S.toList funcs ]

    -- which parameters memory is accessed at, here or in what they are
    -- handed on to
    pointersIn = go (M.map fst shown)
      where
        shown = M.mapWithKey (\f bs -> if null (M.findWithDefault [] f params) then (S.empty, []) else pointerParams rm unitBits wide f bs) framed
        wide r = maybe False ((== rmAddrBits rm) . someBits) (M.lookup r (rmRegs rm)) && not (rmIO rm r)
        go m | m' == m   = M.mapWithKey (\f -> S.filter (`elem` M.findWithDefault [] f params)) m
             | otherwise = go m'
          where m' = M.intersectionWith (\ps (_, on) -> S.union ps (S.fromList [ v | (v, (g, p)) <- on, maybe False (S.member p) (M.lookup g m) ])) m shown

    rm0   = semRegs sem
    rm    = rm0
    -- what a call may change: a direct call with the usual convention to a
    -- function of the image, its summary
    changedBy t c = case (t, c) of
      (Const g, Std _) | Just cs <- M.lookup (fromInteger g) clobbers -> cs
      _ -> callClobbers rm c

    -- the caller-save registers each function may change: those it
    -- writes, and those its direct callees may change (fixpoint). An
    -- indirect call, a helper with its own convention or an unlifted
    -- instruction may change any. Compilers use this for functions they
    -- can see (gcc's IPA-RA keeps a value in a caller-save register
    -- across a call to a function that leaves it alone).
    clobbers = fixc (0 :: Int) (M.map (const S.empty) changes)
    fixc k m | k >= 32 || m' == m = M.map S.toList m'
             | otherwise          = fixc (k + 1) m'
      where m' = M.map (clobbersOf m) changes
    allSave = S.fromList (rmCallerSave rm0)
    clobbersOf m (own, callees) =
      let direct = S.unions (own : [ c | g <- callees, Just c <- [M.lookup g m] ])
      in S.union direct (S.filter (\c -> case rmSplit rm0 c of { hs@(_ : _) -> all (`S.member` direct) hs; [] -> False }) allSave)
    -- of each function: the caller-save registers it changes itself, and the
    -- functions it calls
    -- (of a helper: the register its caller's call put the return address in)
    changes = M.mapWithKey (\f bs -> let ss = concatMap bStmts bs
                                     in (S.unions (S.fromList [ r | f `S.member` helpers, Just l <- [rmLinkReg rm0], r <- rmParts rm0 l, r `S.member` allSave ] : map changed ss), [ g | s <- ss, Just g <- [callee s] ])) blocksOf
    changed s = case s of
      Set w _ -> S.intersection allSave (S.fromList (rmParts rm0 (regName w)))
      Call{} | Just _ <- callee s -> S.empty
             | otherwise -> allSave
      Todo t _ -> maybe allSave (S.intersection allSave . S.fromList . concatMap (rmParts rm0)) (rmUnlifted rm0 t)
      _       -> S.empty
    callee :: Stmt -> Maybe Word64
    callee s = case s of
      Call (Const g) (Std _) _ _ | fromInteger g `M.member` blocksOf -> Just (fromInteger g)
      _ -> Nothing

    -- The mode registers each function returns with a constant in, whatever
    -- path it took: forward over its blocks, the greatest solution of "every
    -- path agrees"; a call leaves what its callee does (fixpoint over the
    -- call graph, starting from nothing known).
    leavesOf f = M.toList (M.findWithDefault M.empty f leaves)
    leaves = fixl (0 :: Int) (M.map (const M.empty) blocksOf)
    fixl n m | n >= 8 || m' == m = m
             | otherwise         = fixl (n + 1) m'
      where m' = M.mapWithKey (leavesWith m) blocksOf
    leavesWith m f bs = case [ foldl (modeStep m) e (bStmts b) | b <- bs, TTRet _ <- [bTerm b], Just e <- [M.lookup (bStart b) ins] ] of
      []       -> M.empty
      e : more -> foldr agreeing e more
      where
        byS = M.fromList [ (bStart b, b) | b <- bs ]
        ins = flow (M.singleton f M.empty) [f]
        flow seen [] = seen
        flow seen (a : work) = case (M.lookup a byS, M.lookup a seen) of
          (Just b, Just e) ->
            let out = foldl (modeStep m) e (bStmts b)
                (seen', more) = foldl (reach out) (seen, []) (succsOf (bTerm b))
            in flow seen' (more ++ work)
          _ -> flow seen work
        reach out (seen, more) s = case M.lookup s seen of
          Nothing -> (M.insert s out seen, s : more)
          Just e | e' /= e   -> (M.insert s e' seen, s : more)
                 | otherwise -> (seen, more)
            where e' = agreeing out e
    agreeing a b = M.mapMaybe id (M.intersectionWith (\x y -> if x == y then Just x else Nothing) a b)
    modeStep m e s = case s of
      Set r v | regName r `elem` rmModes rm0 -> case v of
        Const k -> M.insert (regName r) k e
        _       -> M.delete (regName r) e
      Call t c _ _ -> M.union (case (t, c) of
                                 (Const g, Std _) -> M.findWithDefault M.empty (fromInteger g) m
                                 _ -> M.empty)
                              (foldr M.delete e (changedBy t c))
      Todo{} -> M.empty
      _      -> e
    lift  = semLift sem
    step  = fromIntegral (max 1 (isaAlign isa))
    sites0 = [ (a, a + fromIntegral (insnUnits insn), fromInteger t)
            | a <- everyUnits img step
            , Right insn <- [unitAt isa img a]
            , Call (Const t) _ _ _ <- lift insn
            , inImg t ]
    -- functions only reached through pointers (callbacks, Reset_Handler's
    -- targets): constants the plugin recognises as code pointers
    ptrs  = [ p | a <- everyUnits img step
                , Right insn <- [unitAt isa img a]
                , Set _ (Const v) <- lift insn
                , Just p <- [rmCodePtr rm v], inImage img p ]
    inImg t = t >= 0 && inImage img (fromInteger t)
    -- functions only reached through an address in the data (a table of
    -- handlers, a pointer's initial value): a word, at a place one is kept,
    -- that the plugin recognises as a code pointer, to what reads as a
    -- function: instructions all through, that return or call
    -- (but not a word among the instructions of a function that reaches
    -- where it points: a switch's table of addresses, its targets the
    -- cases; a table of handlers is apart, though one handler may end in a
    -- jump to another)
    inData = [ p | (a, p) <- inData0, not (any (caseOf a p) (S.toList others ++ map snd inData0)) ]
    inData0 = [ (a, p) | a <- everyUnits img (fromIntegral perWord), Just v <- [wordAt a], Just p <- [rmCodePtr rm v], inImage img p, readsAsFunction p ]
    caseOf a p q = q /= p && p `S.member` ss && not (S.null ss) && S.findMin ss <= a && a <= S.findMax ss
      where ss = S.fromList (map fst (bodyOf q))
    others = close roots0 roots0
    roots0 = S.fromList (ptrs ++ isaEntries isa img ++ extra)
    perWord = max 1 (rmAddrBits rm `div` unitBits)
    wordAt a = do
      us <- mapM (imgRead img) [a .. a + fromIntegral perWord - 1]
      pure (foldr (\u acc -> acc * 2 ^ unitBits + toInteger u) 0 (case isaEndian isa of { LittleEndian -> us; BigEndian -> reverse us }))
    readsAsFunction a = not (null body) && all known body && or [ ends ss | (_, ss) <- body ]
      where
        body = bodyOf a
        known (at, ss) = either (const False) (not . isUnknown) (unitAt isa img at) && null [ () | Todo{} <- ss ]
                         && and [ inImg g | Call (Const g) _ _ _ <- ss ]
        ends ss = not (null ([ () | Ret <- ss ] ++ [ () | Call (Const g) _ _ _ <- ss, inImg g ]))
    -- recursive descent with no function boundaries but the entry itself
    bodyOf f = liftFunction isa lift S.empty img f
    callsIn f = S.fromList [ fromInteger t | (_, ss) <- bodyOf f, Call (Const t) _ _ _ <- ss, inImg t ]
    (trusted, funcs) = withHandlers S.empty (S.union roots0 (S.fromList inData))
    -- The functions, given those that are there for sure; and again with
    -- those whose address they use: the interrupt handlers they install, the
    -- tasks they start.
    withHandlers seen roots
      | null new  = now
      | otherwise = withHandlers fs (S.union roots (S.fromList new))
      where
        now@(_, fs) = functionsFrom roots
        new = [ h | f <- S.toList (S.difference fs seen), h <- installs fs f ++ filter (readsAsCode fs) (addressesIn fs f) ++ builtIn fs f, h `S.notMember` fs ]
    installs fs f = case rmHandler rm of
      Just h | not (null (addressesIn fs f)) ->
        [ fromInteger v | b <- propagateAll rm f M.empty (functionCode isa sem fs img f)
                        , Store (Const a) (Const v) <- bStmts b, hdVector h a, inImg v ]
      _ -> []
    -- code pointers a function builds of more than one instruction (movw;
    -- movt), to what reads as a function
    builtIn fs f = [ p | b <- propagateAll rm f M.empty (functionCode isa sem fs img f), Set _ (Const v) <- bStmts b
                       , Just p <- [rmCodePtr rm v], inImage img p, p `S.notMember` fs, readsAsFunction p ]
    -- the constants in a function that could be addresses of others (not
    -- of its own code: a loop's start, Hexagon's @loop0@ puts in sa0, or a
    -- table's base, is no other function)
    addressesIn fs f = [ a | let body = bodyOf f, let own = S.fromList (map fst body)
                           , (_, ss) <- body, Set _ (Const v) <- ss, inImg v, let a = fromInteger v
                           , a `S.notMember` fs, a `S.notMember` own ]
    -- Where nothing tells the address of code from a number ('rmCodePtr'),
    -- what is there does: instructions all through, with a call of a known
    -- function among them. No table of data reads like that.
    readsAsCode fs a = all known body && or [ fromInteger g `S.member` fs | (_, ss) <- body, Call (Const g) _ _ _ <- ss ]
      where
        body = bodyOf a
        known (at, ss) = either (const False) (not . isUnknown) (unitAt isa img at) && null [ () | Todo{} <- ss ]
                         && and [ inImg g | Call (Const g) _ _ _ <- ss ]
    close acc frontier
      | S.null frontier = acc
      | otherwise = let new = S.unions (map callsIn (S.toList frontier)) `S.difference` acc
                    in close (S.union acc new) new
    functionsFrom roots = (sure, S.union sure (S.fromList [ t | (_, t) <- sitesAround sure, Right insn <- [unitAt isa img t], not (isUnknown insn) ]))
      where sure = close roots roots
    -- (what data read as a call leads to may be no code either)
    sites = sitesAround trusted
    -- The swept calls, but for a call decoded in the middle of known code,
    -- which is a misaligned decode (sites in code nothing known reaches still
    -- count: interrupt handlers, code only reached through pointers), and
    -- but for one from outside known code into the middle of a known
    -- function: that is data read as a call (Hexagon's constants come before
    -- its code, and nearly every word of them decodes, often as a call), and
    -- would make the function's own jump there a tail call.
    sitesAround sure = [ (r, t) | (a, r, t) <- sites0
                                , a `S.member` known || (a `S.notMember` covers && not (inside t)) ]
      where
        inside t = t `S.member` known && t `S.notMember` sure
        -- the code the trusted functions are made of: instruction starts, and
        -- every unit their instructions cover
        known  = S.fromList [ a | f <- S.toList sure, (a, _) <- bodyOf f ]
        covers = S.fromList [ u | a <- S.toList known, Right insn <- [unitAt isa img a]
                                , u <- [a .. a + fromIntegral (max 1 (insnUnits insn)) - 1] ]

    unitBits = case isaUnit isa of { ByteAddressed -> 8; WordAddressed n -> n }
    blocksOf = M.map (asUsual helpers) asLifted
    asLifted = M.fromList [ (f, functionCode isa sem funcs img f) | f <- S.toList funcs ]
    helpers = helpersOf rm asLifted
    -- each function's frame, given what all of them take: asked for many
    -- times below, worked out once
    framedAt f = M.findWithDefault (frameWith taken f) f frameTable
    frameTable = ML.fromList [ (f, frameWith taken f) | f <- M.keys blocksOf ]
    frameWith (ps, ss) f = framePass (if f `S.member` leavesRare then rm else rm { rmRareRets = [] }) unitBits (calleeSlots ss) (M.findWithDefault [] f onStack) f
                       (map (withoutFillers ps) (annotateCalls rm (fmap (map fst) . (`M.lookup` ps)) (`M.lookup` clobbers) leavesOf (\g -> [ r | g `S.member` leavesWide, Just r <- [pairSecond rm] ]) (M.findWithDefault [] f blocksOf)))

    -- A parameter that the callee does not read is given to it only where the
    -- caller sets the register for the call, not where something is left in it.
    withoutFillers ps b = b { bStmts = zipWith given (scanl setFor S.empty (bStmts b)) (bStmts b) }
      where
        given set (Call t@(Const g) c args res) =
          Call t c [ a | a@(Arg r _) <- args, (regName r, False) `notElem` M.findWithDefault [] (fromInteger g) ps || regName r `S.member` set ] res
        given _ s = s
        setFor set s = case s of
          Set r _ -> S.union set (S.fromList (rmOverlaps rm (regName r)))
          Call{}  -> S.empty
          _       -> set
    readOnes = M.map (map fst . filter snd)

    calleeSlots ss (SomeExpr t) = case t of
      Const g -> OnStack (M.findWithDefault [] (fromInteger g) ss) (M.findWithDefault [] (fromInteger g) onStack)
      -- (a call through a pointer: what any function of the program reads
      -- and leaves, at each offset the widest)
      _       -> OnStack (widestAt (concat (M.elems ss))) (widestAt (concat (M.elems onStack)))
    widestAt xs = M.toList (M.fromListWith max xs)
    onStack = stackResults rm unitBits plainFrames
    plainFrames = M.mapWithKey (\f bs -> frAtEntry (framePass rm unitBits (const (OnStack [] [])) [] f bs)) blocksOf
    -- Functions that change stacks return to somebody else's caller, if to
    -- anyone: they have no results. (After an instruction that is not lifted
    -- nobody knows where the stack pointer is; that is something else.)
    switching f = maybe False null (M.lookup f plainFrames)
                  && maybe False (\bs -> not (null bs) && null [ () | b <- bs, Todo{} <- bStmts b ]) (M.lookup f blocksOf)

    -- what returns from an interrupt, and is not called
    handler f = case rmHandler rm of
      Just h  -> f `S.notMember` called && or [ i == hdReturn h | b <- M.findWithDefault [] f blocksOf, Intrinsic i <- bStmts b ]
      Nothing -> False

    -- parameters are found after the frame pass: "push {r2, r3, lr}" only
    -- reserves stack space, and the dead stores it becomes do not count
    --
    -- Parameters and results are one question. What a function returns is
    -- what its callers read after the call, and passing a register on to the
    -- next call is such a read; what it takes includes what reaches its
    -- return unwritten, if a caller reads that. So both are found together,
    -- as the least solution, starting from none: a register is a parameter
    -- or a result only when some code reads it, never because two functions
    -- each assume the other does.
    --
    -- What might be read (by code that is not lifted, by callers nobody
    -- knows) is no evidence: followed through every caller and callee it
    -- makes most of the program pass registers around that no instruction
    -- looks at. It counts once, at the end, for the function concerned.
    --
    -- What a function takes ('Taken') is its argument registers and its
    -- stack arguments, always both: a register can reach a callee through
    -- the stack, and the other way round.
    taken@(params', stackSlots) = takenStep Possible everyone tk us
    params = M.map (map fst) params'
    usedRets = M.mapWithKey seen (M.unionWith S.union wide (retsStep Possible everyone True (readOnes (fst tk)) us))
    seen f rs | switching f || handler f = S.empty
              | otherwise   = flip S.filter rs (\r -> not (isRare r) || maybe False (S.member r) (M.lookup f us))
    -- (The guess of a pair, 'wide', is no evidence either: it is not in
    -- 'us'. It is what its function returns, so it reaches what that
    -- function takes ('takenBy'), and of its callees only those that are
    -- guessed to leave a pair themselves ('readsAfter').)
    (tk, us) = fixp (0 :: Int) Nothing ((M.fromList [ (f, []) | f <- S.toList funcs ], M.empty)
                               , M.map (const S.empty) (retsStep Seen everyone True M.empty M.empty))
    everyone = const True
    fixp n before now@(t@(ps, ss), u)
      | next == now = now
      | otherwise   = fixp (n + 1) (Just now) next
      where
        -- Only what depends on something new is looked at again: a function
        -- whose own results are, or what one that it calls takes.
        again f = case before of
          Nothing -> True
          Just ((ps0, ss0), u0) -> differs u0 u f || any (\g -> differs ps0 ps g || differs ss0 ss g) (M.findWithDefault [] f calls)
        anew = case before of { Nothing -> True; Just (t0, _) -> t0 /= t }
        differs a b f = M.lookup f a /= M.lookup f b
        (ps1, ss1) = takenStep Seen again t u
        ps' = M.union ps1 ps
        ss' = M.union ss1 ss
        -- It only grows, so it ends; except that a function which pops its
        -- stack and jumps to itself (data read as code) takes one more slot
        -- each round, so after enough rounds the slots stay as they are.
        next = ((ps', if n < 64 then M.unionWith widest ss ss' else ss), M.unionWith S.union u (retsStep Seen again anew (readOnes (fst t)) u))
    widest a b = sortOn (abs . fst) (M.toList (M.fromListWith max (a ++ b)))
    -- (of the functions asked for)
    takenStep ev which t u = (M.map fst new, M.filter (not . null) (M.map snd new))
      where new = M.mapWithKey (\f _ -> takenBy ev t u f) (M.filterWithKey (\f _ -> which f) blocksOf)
    calls = M.map (\bs -> nub [ fromInteger g | b <- bs, Call (Const g) _ _ _ <- bStmts b ]) blocksOf
    takenBy ev t u f
      | handler f = ([], [])
      | otherwise = (paramsOf cfg (M.findWithDefault S.empty f notGiven) (not (null slots || callersKnown f)) f bs, slots)
      where
        fr  = frameWith t f
        bs  = frBlocks fr
        cfg = paramCfg ev rm unitBits (firstResult f) (f `S.member` pointedTo) (S.filter (\r -> mayChange f r && (isResult r || isOther r)) . halves . S.toList <$> M.lookup f (M.unionWith S.union wide u)) bs
        -- incoming stack slots read before being written ("stk_*"
        -- variables), or read at all when the frame is kept as memory
        slots = sortOn (abs . fst) $ frIncoming fr ++
          [ (c, n) | r <- S.toList (liveIn cfg f bs), take 3 r == "stk"
                   , Just c <- [M.lookup r (frSlots fr)], Just n <- [M.lookup r (frLocals fr)] ]

    -- What a function is surely not given, though it may read it (a variable
    -- that some path leaves unset): the argument registers that at one of
    -- the calls to it hold only what an earlier call left in them. No
    -- compiler passes that on. One call is enough, the function has the
    -- same parameters at all of them.
    notGiven = M.fromListWith S.union
      [ (fromInteger g, S.filter (\r -> any (`S.member` l) (rmOverlaps rm r)) allArgs)
      | f <- S.toList trusted, Just bs <- [M.lookup f blocksOf]
      , let at = leftOver f bs
      , b <- bs, Just l0 <- [M.lookup (bStart b) at]
      , (l, Call (Const g) (Std _) _ _) <- zip (scanl leftAfter l0 (bStmts b)) (bStmts b) ]
    allArgs = S.fromList (rmArgRegs rm)
    -- at each block that is reached: the registers that hold such leavings,
    -- whatever way led there
    leftOver f bs = go (M.singleton f S.empty) [f]
      where
        byS = M.fromList [ (bStart b, b) | b <- bs ]
        go m [] = m
        go m (a : work) = case (M.lookup a byS, M.lookup a m) of
          (Just b, Just l) ->
            let out = foldl leftAfter l (bStmts b)
                new = [ (s, l') | s <- nub (succsOf (bTerm b)), let { old = M.lookup s m; l' = maybe out (S.intersection out) old }, Just l' /= old ]
            in go (M.union (M.fromList new) m) (map fst new ++ work)
          _ -> go m work
    leftAfter l s = case s of
      Set r _ -> l `S.difference` S.fromList (rmOverlaps rm (regName r))
      Call t c@(Std _) _ _ -> S.filter (not . resultOf t) (S.union l (S.fromList (changedBy t c)))
      Call{}  -> S.empty
      Todo{}  -> S.empty
      _       -> l

    -- a register a result of this function can be in (the rare ones only of
    -- a function seen to leave something there)
    resultOf t r = isResult r && (not (isRare r) || case t of { Const g -> fromInteger g `S.member` leavesRare; _ -> False })

    -- a register results come in, by the convention. Code that no compiler
    -- made has results in others too: 'otherReads'
    isResult r = any (`elem` concatMap (rmParts rm) (rmRetRegs rm ++ rmRareRets rm)) (rmOverlaps rm r)

    -- the registers callers read after a call to each function, along every
    -- path until overwritten; reaching a caller's return reads what that
    -- caller itself returns. Code no known function contains is scanned
    -- straight on from the call. (One step of 'fixp', of the callers asked
    -- for, and of such code if asked for; a function nothing calls directly
    -- has no entry.)
    retsStep :: Evidence -> (Word64 -> Bool) -> Bool -> M.Map Word64 [String] -> M.Map Word64 (S.Set String) -> M.Map Word64 (S.Set String)
    retsStep ev which swept ps us = M.unionWith S.union (otherReads which ps us) $ M.mapWithKey pairUp $ M.map (S.filter isResult) $ M.unionWith S.union
      (M.fromListWith S.union
         [ (fromInteger t, readsAfter ev ps us g (fromInteger t) byS b j)
         | (g, bs) <- M.toList blocksOf, which g
         , let byS = M.fromList [ (bStart b', b') | b' <- bs ]
         , b <- bs, (j, Call (Const t) _ _ _) <- zip [0 :: Int ..] (bStmts b) ])
      (M.fromListWith S.union [ (t, usedAfter ev ps t after) | swept, (after, t) <- sites ])
    -- A function known to change a register the convention has for no result,
    -- of which some bit matters to a caller after the call, returns it: what
    -- the caller reads there is the callee's, whoever wrote the code. By all
    -- the ways on from the call (no limit), and by bits, so that the upper
    -- ones around a byte write, which reach nothing, are no reading.
    otherReads :: (Word64 -> Bool) -> M.Map Word64 [String] -> M.Map Word64 (S.Set String) -> M.Map Word64 (S.Set String)
    otherReads which ps us = M.fromListWith S.union
      [ (f, rs)
      | (g, bs) <- M.toList blocksOf, which g
      , let -- what the caller itself returns (if its callers are not all
            -- known, its first result or its pair too)
            returned = S.unions (M.findWithDefault S.empty g us : if callersKnown g then [] else [halves (firstResult g), M.findWithDefault S.empty g wide])
            named  = S.unions (returned : [ S.fromList (stmtNames s) | b <- bs, s <- bStmts b ] ++ [ S.fromList (termRegs (bTerm b)) | b <- bs ])
            left   = M.fromList [ (t, cs) | b <- bs, Call (Const t) (Std _) _ _ <- bStmts b
                                          , Just all' <- [M.lookup (fromInteger t) clobbers]
                                          , let cs = S.filter isOther (S.fromList (concatMap (rmOverlaps rm) all'))
                                          , any (`S.member` named) cs ]
      , not (M.null left)
      , let cfg = LiveCfg { lcRm = rm, lcSigs = [], lcAll = S.empty, lcAtRet = const returned
                          , lcCallRd = \(SomeExpr t) -> case t of { Const h -> S.fromList (M.findWithDefault [] (fromInteger h) ps); _ -> S.empty }
                          , lcResults = \_ _ -> [], lcUnit = unitBits }
            live  = M.fromListWith S.union [ (t, l) | (Call (Const t) _ _ _, l) <- liveAfterCalls cfg bs ]
            asked = askedAfterCalls cfg bs
      , (t, cs) <- M.toList left
      , let f  = fromInteger t
            at m = M.findWithDefault S.empty t m
            rs = S.filter (\r -> r `S.member` at live && (r `S.member` at asked || rmOverlaps rm r /= [r])) cs
      , not (S.null rs) ]
    -- (not the stack pointer, a device's register or one of the core's own;
    -- nor one wider than what a call gives back in C)
    isOther r = not (isResult r) && Just r /= rmSP rm && not (rmIO rm r)
                && maybe False ((<= 64) . someBits) (M.lookup r (rmRegs rm))
    isRare r = any (`elem` rmRareRets rm) (rmOverlaps rm r)
    -- The second register of a pair read alone after a call to a function
    -- that leaves a pair is a half of that pair (on the C28x P, the low
    -- half: all a caller that narrows the result to 32 bits reads), so the
    -- function returns the pair, and takes what it needs for both halves.
    -- (Read alone after another function it is no result: 'normRets'.)
    pairUp t rs = case (rmPair rm, pairSecond rm) of
      (Just (lo, hi), Just second)
        | t `S.member` leavesWide, has second, let other = if second == lo then hi else lo, not (has other) -> S.union rs (halves [other])
      _ -> rs
      where has r = any (`S.member` rs) (rmOverlaps rm r)

    -- What a function returns: what its callers read, and when they are not
    -- all known, the first result register if the function writes it or
    -- leaves in it its own argument or what a call returned (a caller through a pointer may read
    -- it; returning it is never wrong).
    results f = case M.findWithDefault [] f rets of
      rs | callersKnown f || handler f -> rs
         | Just r <- M.lookup f leavesFloat -> r : filter (`notElem` rmOverlaps rm r) rs
         | otherwise -> [ r | r <- take 1 (rmRetRegs rm), not (any (`elem` rmOverlaps rm r) rs), leaves r ] ++ rs
      where
        leaves r = or [ regName w `elem` rmOverlaps rm r | b <- bs, Set w _ <- bStmts b ] || returnsArgument rm bs
                   || or [ True | b <- bs, Call t _ _ _ <- bStmts b, returns r t ]
        returns r t = case t of
          Const g | Just rs <- M.lookup (fromInteger g) rets -> any (`elem` rmOverlaps rm r) rs
          _ -> True
        bs = M.findWithDefault [] f framed
    -- The functions with callers nobody knows that return an integer in two
    -- registers: they leave both ('leavesPair'), or call such a function last.
    wide = M.fromList [ (f, halves [lo, hi]) | Just (lo, hi) <- [rmPair rm], f <- S.toList leavesWide
                                             , not (callersKnown f), M.notMember f leavesFloat ]
    leavesWide = foldr (\_ s -> M.keysSet (M.filter (leavesPair rm unitBits (`S.member` s)) blocksOf)) S.empty [1 .. 4 :: Int]
    -- the functions that seem to return a float ('floatResult'); a result
    -- can come from a function called last, a few calls deep
    leavesFloat = foldr (\_ m -> M.mapMaybe (floatResult rm unitBits (`M.lookup` m)) blocksOf) M.empty [1 .. 4 :: Int]
    firstResult f = maybe (take 1 (rmRetRegs rm)) pure (M.lookup f leavesFloat)
    framed = M.mapWithKey (\f _ -> frBlocks (framedAt f)) blocksOf
    -- the functions with callers that no direct call shows: their address is a
    -- constant in the code, or a word of the image (a table of handlers)
    pointedTo = S.fromList (ptrs ++ [ f | v <- constants ++ stored, Just f <- [M.lookup v byPointer] ])
    byPointer = M.fromList [ (toInteger f .|. rmCodeBits rm, f) | f <- S.toList funcs ]
    constants = [ v | bs <- M.elems blocksOf, b <- bs, Set _ (Const v) <- bStmts b ]
    stored    = [ sum [ toInteger u * 2 ^ (unitBits * i) | (i, u) <- zip [0 ..] us' ]
                | a <- everyUnits img pointer, Just us' <- [mapM (imgRead img) [a .. a + pointer - 1]] ]
    pointer   = fromInteger (unitsIn unitBits (rmAddrBits rm)) :: Word64
    called = S.fromList ([ fromInteger t | bs <- M.elems blocksOf, b <- bs, Call (Const t) _ _ _ <- bStmts b ] ++ map snd sites)
    callersKnown f = f `S.member` called && f `S.notMember` pointedTo

    -- a register the callee leaves alone still holds the caller's value
    -- after the call: only what the callee may change can be returned
    rets = M.mapWithKey (\f us' -> let rs = S.filter (mayChange f) us' in normRets rm (f `S.member` leavesWide) rs ++ otherRets rs) usedRets
    -- (a part of another one that is there is in it)
    otherRets rs = [ r | r <- S.toList rs, isOther r, not (any (\q -> q /= r && r `elem` rmParts rm q) (S.toList rs)) ]
    mayChange f r = (not (isRare r) || f `S.member` leavesRare) && case M.lookup f clobbers of
      Nothing -> True
      Just cs -> any (`elem` cs) (rmOverlaps rm r)
    leavesRare = M.keysSet (M.filter (\bs -> not (null (rmRareRets rm)) && all (leftUnused rm unitBits bs) (rmRareRets rm)) blocksOf)

    readsAfter ev ps us g callee byS b0 j0 = go (300 :: Int) S.empty [(drop (j0 + 1) (bStmts b0), bTerm b0, M.empty)] S.empty
      where
        -- exactly what the caller returns: a caller returning AL reads AL,
        -- not the ACC around it
        -- (and one whose callers are not all known may return the first
        -- result register, so what it called last may have set it; and a
        -- pair, when it is guessed to return one, but only to a callee that
        -- is guessed to leave one too: 'leavesPair' follows the ways back a
        -- few blocks only, and on a longer one a callee that left something
        -- else in the second register would be taken to return it)
        callerRets = M.findWithDefault S.empty g us `S.union`
                     (if callersKnown g then S.empty else halves (firstResult g)) `S.union`
                     (if callee `S.member` leavesWide then M.findWithDefault S.empty g wide else S.empty)
        go _ _ [] acc = acc
        go n seen ((ss, t, k) : work) acc
          | n <= 0 = acc
          | otherwise =
              let (acc', k', stop) = stmts ss k acc
              in if stop || gone k' then go (n - 1) seen work acc'
                 else let rdT = newReads k' (termRegs t)
                          acc2 = S.union acc' rdT
                          nexts = [ (bStmts b, bTerm b, k') | s' <- succsOf t, not ((s', k') `S.member` seen)
                                                            , Just b <- [M.lookup s' byS] ]
                          seen' = foldr S.insert seen [ (s', k') | s' <- succsOf t ]
                          atRet = case t of { TTRet _ -> newReads k' (S.toList callerRets); _ -> S.empty }
                      in go (n - 1) seen' (nexts ++ work) (S.unions [acc2, atRet])
        stmts [] k acc = (acc, k, False)
        stmts (s : rest) k acc =
          let rd = newReads k
          in case s of
               Set r e | Just k' <- copied k r e -> stmts rest k' acc
                       | otherwise -> stmts rest (wrote k (rmParts rm (regName r))) (S.union acc (rd (names e)))
               Call t@(Const g') c _ _ ->
                 stmts rest (wrote k (changedBy t c))
                       (S.union acc (rd (M.findWithDefault [] (fromInteger g') ps)))
               Call t c _ _ -> stmts rest (wrote k (changedBy t c)) (S.unions [acc, rd (names t ++ passedOn ev ++ leftFor callee), putFor k])
               -- what it reads counts; past it nothing is known
               Todo _ (ReadsRegs rs) -> (S.union acc (rd (map someName rs)), k, True)
               Todo _ ReadsAny       -> (S.union acc (rd (unseen ev)), k, True)
               _ -> stmts rest k (S.union acc (rd (stmtNames s)))

    -- nothing is left of what the call returned: all of it overwritten, and
    -- no copy
    gone k = all (\p -> M.lookup p k == Just Nothing) (S.toList resultParts) && not (any (maybe False (`S.member` resultParts)) (M.elems k))
    resultParts = S.filter isResult (halves (M.keys (rmRegs rm)))

    -- a register that is exactly a pair of halves is read as its halves:
    -- after MOVB AH,#0 and MOVB AL,#0 a read of ACC reads nothing older
    halves = S.fromList . concatMap split
      where split r = case rmSplit rm r of { [] -> [r]; hs -> concatMap split hs }

    -- What is known of the registers since the call: those overwritten
    -- have nothing of what it left, or the copy of another one. To copy a
    -- result is not to read it (a copy can be wider than what is in use of
    -- it); to read the copy is.
    newReads k rs = S.fromList [ p | r <- S.toList (halves rs), p <- left k r ]
    left k r = maybe [r] (maybe [] pure) (M.lookup r k)
    wrote k rs = foldr (`M.insert` Nothing) k rs
    copied :: M.Map String (Maybe String) -> Reg w -> Expr w -> Maybe (M.Map String (Maybe String))
    copied k r e = case e of
      RegE v | not (rmIO rm (regName r)), let { to = inOrder (regName r); from = inOrder (regName v) }, map size to == map size from ->
        Just (foldr (\(a, b) -> M.insert a (listToMaybe (left k b))) (wrote k (rmParts rm (regName r))) (zip to from))
      -- (a flag made of flags, of which one may still be from before: ARM's
      -- "higher", of the carry, at each instruction that sets the others;
      -- the C28x's count of overflows, of itself. Read when it is tested)
      _ | flag (regName r), [ p ] <- S.toList (newReads k (names e)), flag p ->
          Just (M.insert (regName r) (Just p) (wrote k (rmParts rm (regName r))))
      _ -> Nothing
    flag = rmVirtual rm
    inOrder r = case rmSplit rm r of { [] -> [r]; hs -> concatMap inOrder hs }
    size r = maybe 0 someBits (M.lookup r (rmRegs rm))

    -- what code that is not lifted reads of a call's results
    unseen ev = case ev of { Seen -> []; Possible -> rmRetRegs rm }

    -- what a call through a pointer reads of them: its arguments are not
    -- known, so the first result may be one. (The second result register
    -- is not considered: hardly any function has one, and every function
    -- called before such a call would seem to.)
    passedOn ev = case ev of { Seen -> []; Possible -> filter (`elem` rmArgRegs rm) (take 1 (rmRetRegs rm)) }
    -- but one that an instruction copied into an argument register is
    -- passed: compilers copy nothing for no use (a copy alone is no read,
    -- 'newReads', and nothing later in this code reads it)
    putFor k = S.fromList [ p | r <- S.toList (halves (rmArgRegs rm)), Just (Just p) <- [M.lookup r k] ]
    -- and so is a result left where the argument goes, by a function that
    -- leaves one there: in no instruction of the caller, but the callee
    -- wrote it for somebody ('leavesIn')
    leftFor callee = filter (`elem` rmArgRegs rm) $
      (if callee `S.member` leavesFirst || callee `M.member` leavesFloat then firstResult callee else [])
      ++ (if callee `S.member` leavesWide then maybe [] pure (pairSecond rm) else [])
    leavesFirst = foldr (\_ s -> M.keysSet (M.filter (leavesIn rm unitBits (take 1 (rmRetRegs rm)) (`S.member` s)) blocksOf)) S.empty [1 .. 4 :: Int]

    -- registers read after a call site, before being overwritten:
    -- straight-line, up to 16 instructions, through a jump (to where the
    -- cases of a switch meet), stopping at other control flow
    usedAfter ev ps callee a0 = go a0 (0 :: Int) M.empty S.empty
      where
        go a n killed acc
          | n >= 16 = acc
          | otherwise = case unitAt isa img a of
              Left _ -> acc
              Right insn -> walk (lift insn) killed acc
                              (\k' acc' -> go (a + fromIntegral (max 1 (insnUnits insn))) (n + 1) k' acc')
                              (\t k' acc' -> go t (n + 1) k' acc')
        walk [] k acc cont _ = cont k acc
        walk (s : rest) k acc cont jump =
          let rd = newReads k
          in case s of
               Set r e | Just k' <- copied k r e -> walk rest k' acc cont jump
                       | otherwise -> walk rest (wrote k (rmParts rm (regName r))) (S.union acc (rd (names e))) cont jump
               Store{}   -> walk rest k (S.union acc (rd (stmtNames s))) cont jump
               Goto t    -> jump t k acc
               Call (Const g) _ _ _ -> S.union acc (rd (M.findWithDefault [] (fromInteger g) ps))
               Call t _ _ _ -> S.unions [acc, rd (names t ++ passedOn ev ++ leftFor callee), putFor k]
               Todo _ (ReadsRegs rs) -> S.union acc (rd (map someName rs))
               Todo _ ReadsAny       -> S.union acc (rd (unseen ev))
               Intrinsic _ -> walk rest k acc cont jump
               Comment _ -> walk rest k acc cont jump
               _         -> S.union acc (rd (stmtNames s))   -- branches, return: stop

-- | Parameters, and whether the function reads each: argument registers live
-- on entry, by bits ('askedAtEntry'). With positional
-- arguments (AAPCS), using argument k means arguments 0..k-1 exist too.
--
-- So does a stack argument: the registers (for integers) were full. That matters to a
-- caller that goes by the calling convention and not by this list (a call
-- through a pointer), which is what @full@ says.
--
-- Not a parameter is what no caller can be passing (@notGiven@).
paramsOf :: LiveCfg -> S.Set String -> Bool -> Word64 -> [TBlock] -> [(String, Bool)]
paramsOf cfg notGiven full entry bs =
  let rm   = lcRm cfg
      live = askedAtEntry cfg entry bs `S.difference` notGiven
      picked = pick [] (rmArgRegs rm)
        where isLive a = a `S.member` live || (not (null (rmSplit rm a)) && all (`S.member` live) (rmSplit rm a))
              pick acc [] = reverse acc
              pick acc (a : as)
                | isLive a, not (any (\p -> a `elem` rmOverlaps rm p) acc), not (inHalves a) = pick (a : acc) as
                | otherwise = pick acc as
      -- Two narrow arguments, and not one in both registers: nothing reads
      -- them as one. (Unless they are the half of an argument twice as wide.)
      inHalves a = case rmSplit rm a of
        hs@(_ : _) -> all (`elem` usualArgs rm) hs && not (readWhole a hs) && not (maybe False paired (rmPair rm))
        [] -> False
        where paired (lo, hi) = (a == hi && any (`S.member` live) (rmOverlaps rm lo)) || (a == lo && any (`S.member` live) (rmOverlaps rm hi))
      -- is it read as it came, on some way from the entry?
      readWhole a hs = go S.empty [entry]
        where
          byS = M.fromList [ (bStart b, b) | b <- bs ]
          go _ [] = False
          go seen (s : work)
            | s `S.member` seen = go seen work
            | otherwise = case M.lookup s byS of
                Nothing -> go (S.insert s seen) work
                Just b  -> case scan (bStmts b) of
                  Just found -> found || go (S.insert s seen) work
                  Nothing    -> a `elem` termRegs (bTerm b) || returned (bTerm b) || go (S.insert s seen) (succsOf (bTerm b) ++ work)
          -- what came in is also the result, in both
          returned t = case t of
            TTRet as -> all (`S.member` expandLive rm (lcAtRet cfg as)) hs
            _        -> False
          -- Nothing: not read, and still there at the end
          scan [] = Nothing
          scan (s : ss)
            | a `elem` stmtNames s = Just True
            | any (`elem` (a : hs)) (concatMap (rmParts rm) (writes s)) = Just False
            | otherwise = scan ss
          writes s = case s of { Set r _ -> [regName r]; Call{} -> rmCallerSave rm; _ -> [] }
      -- of the registers before the last one used, each is an argument
      upTo row = case [ i | (i, as) <- zip [0 :: Int ..] row, full && not (all (all (rmFloatReg rm)) row) || any (`elem` picked) as ] of
        [] -> []
        is -> [ a | as <- take (maximum is + 1) row
                  , a <- take 1 (filter (`elem` picked) as ++ reverse as) ]
  in [ (a, a `elem` picked) | a <- [ a' | a' <- picked, a' `notElem` concat (concat (rmArgOrder rm)) ] ++ concatMap upTo (rmArgOrder rm) ]

-- | Liveness for parameter discovery: at a return, what the callers read is
-- live. When the callers are unknown, the parts of the first return
-- register that the function writes somewhere are (a
-- parameter may only flow into the result; a function that writes only
-- AL returns at most AL, so this does not make ACC a parameter). An
-- unlifted instruction reads what its plugin says; one that may read
-- anything, and unknown code past the lifted region, may read every
-- usual argument register (inventing a parameter is harmless, losing one is
-- not).
paramCfg :: Evidence -> RegModel -> Int -> [String] -> Bool -> Maybe (S.Set String) -> [TBlock] -> LiveCfg
paramCfg ev rm unitBits result pointed callersRead bs = LiveCfg
  { lcRm = rm, lcSigs = [], lcAll = possibly (S.fromList (usualArgs rm)), lcAtRet = \as -> S.union atReturn (S.fromList (map someName (concat [ regsOf e | Arg _ e <- as ])))
  , lcCallRd = const S.empty
  , lcResults = \_ _ -> [], lcUnit = unitBits }
  where
    atReturn = case callersRead of
      Just rs | pointed   -> S.union rs (possibly atRet)
              | otherwise -> rs
      Nothing             -> possibly atRet
    possibly rs = case ev of { Seen -> S.empty; Possible -> rs }
    written = S.fromList (concat [ concatMap (rmParts rm) (writes s) | b <- bs, s <- bStmts b ])
    writes s = case s of
      Set r _ -> [regName r]
      Call{}  -> rmCallerSave rm          -- the result may be the callee's
      _       -> []
    atRet = S.fromList [ p | c <- result, p <- rmParts rm c
                           , p `S.member` written || returnsArgument rm bs ]

-- | Does a function write a register, not use what it wrote, and return?
-- Compilers leave no such writes: the value is for the caller. (Except that
-- a push may save a register only to make room, and the pop restore it.)
leftUnused :: RegModel -> Int -> [TBlock] -> String -> Bool
leftUnused rm unitBits bs r = not saved && or [ True | b <- bs, left (bStart b) False (bStmts b) ]
  where
    parts = rmOverlaps rm r
    -- (the entry block is the first)
    saved = or [ True | b <- take 1 bs, let entering = takeWhile (not . sets) (bStmts b)
                      , Store a (RegE v) <- entering, regName v `elem` parts, any (`elem` names a) (rmSP rm) ]
    sets s = case s of { Set v _ -> regName v `elem` parts; Call{} -> True; _ -> False }
    liveOut = liveness LiveCfg { lcRm = rm, lcSigs = [], lcAll = S.empty, lcAtRet = const (M.keysSet (rmRegs rm) S.\\ S.fromList parts)
                               , lcCallRd = const (S.singleton r), lcResults = \_ _ -> [], lcUnit = unitBits } bs
    left a w [] = w && not (any (`S.member` M.findWithDefault S.empty a liveOut) parts)
    left a w (s : ss) = case s of
      Set v _ | regName v `elem` parts -> left a True ss
      Call{} -> left a False ss
      _ -> left a (w && not (any (`elem` parts) (stmtNames s))) ss

-- | Does a function leave an integer in two registers ('rmPair')? It wrote
-- the second, or a call it made last returned one, and no code looks at it
-- again ('leftUnused'). The flags computed from it are no such code: nobody
-- tests those of the high half, and the carry of the low half goes into the
-- high one. (Given the same of the functions it calls.)
--
-- But not when a way to a return leaves in the second register what a
-- callee that returns no pair left there: that is no value of the
-- function's, and a caller that took the pair would read it. (One way that
-- leaves a pair was taken as enough, as returning more seemed never wrong;
-- on a real image a function of that kind returned the pair, and every
-- callee on its other ways was then taken to return the second register.)
leavesPair :: RegModel -> Int -> (Word64 -> Bool) -> [TBlock] -> Bool
leavesPair rm unitBits ofCallee bs = isJust (rmPair rm) && leavesIn rm unitBits (maybe [] pure (pairSecond rm)) ofCallee bs

-- | Does a function leave a value in this result register (or none given)?
-- As 'leavesPair' says of a pair's second.
leavesIn :: RegModel -> Int -> [String] -> (Word64 -> Bool) -> [TBlock] -> Bool
leavesIn rm unitBits reg ofCallee bs =
  (any (\r -> leftUnused rm unitBits (if Just r == (fst <$> rmPair rm) && Just r == pairSecond rm then withoutFlags else tested) r) reg
   || Just Leaves `elem` ways)
  && Just CalleeLeft `notElem` ways
  where
    ways = [ endsIn (4 :: Int) b | b <- tested, TTRet _ <- [bTerm b] ]
    -- (the code before the return may be in blocks of its own, the return
    -- shared by several ways there: one of them that leaves a pair is
    -- enough, unless another leaves a callee's)
    endsIn :: Int -> TBlock -> Maybe Way
    endsIn n b = case ends (reverse (bStmts b)) of
      Just e -> Just e
      Nothing | n > 0 -> let ws = map (endsIn (n - 1)) (into b)
                         in case [ w | w <- [CalleeLeft, Leaves, Other], Just w `elem` ws ] of
                              w : _ -> Just w
                              [] -> Nothing
              | otherwise -> Nothing
    into b = [ p | p <- tested, bStart b `elem` succsOf (bTerm p) ]
    withoutFlags = [ b { bStmts = [ s | s <- bStmts b, not (setsFlag s) ] } | b <- bs ]
    setsFlag s = case s of { Set f _ -> rmVirtual rm (regName f); _ -> False }
    -- without the flags nobody tests
    tested = dse LiveCfg { lcRm = rm, lcSigs = [], lcAll = S.empty, lcAtRet = const (S.filter (not . rmVirtual rm) (M.keysSet (rmRegs rm)))
                         , lcCallRd = const S.empty, lcResults = \_ _ -> [], lcUnit = unitBits } bs
    -- after the call, nothing but the restoring of registers; or the second
    -- register written and not read again (flags aside, as above: those
    -- left are tested, and a comparison of the second register that a
    -- branch tests is a read of it. Skipping them took a counter compared
    -- before the return for the high half of a result)
    ends (s : ss) = case s of
      Call (Const g) _ _ _ -> Just (if ofCallee (fromInteger g) then Leaves else CalleeLeft)
      Call{} -> Just Other
      Todo{} -> Just Other
      Set v _ | rmVirtual rm (regName v), not (any (`elem` second) (stmtNames s)) -> ends ss
              | any (`elem` second) (stmtNames s) && regName v `notElem` second -> Just Other
              | regName v `elem` second -> Just Leaves
              | otherwise -> ends ss
      _ | any (`elem` second) (stmtNames s) -> Just Other
        | otherwise -> ends ss
    ends [] = Nothing
    second = concatMap (rmOverlaps rm) reg

-- | What a way to a return leaves in the second register of a pair: a
-- value of the function's (or of a callee that leaves a pair), what a
-- callee that leaves none left there, or something else (it was read).
data Way = Leaves | CalleeLeft | Other
  deriving (Eq)

-- | The register a function seems to return a float in, when its callers do
-- not say: the one for floats and the first result register are often both
-- written, one of them for something else on the way. The result is what
-- nothing reads after it was written; if that does not tell them apart,
-- what was written last. (Given the same of the functions it calls.)
floatResult :: RegModel -> Int -> (Word64 -> Maybe String) -> [TBlock] -> Maybe String
floatResult rm unitBits ofCallee bs0 = case filter (rmFloatReg rm) (rmRetRegs rm) of
  r : _ | or [ True | b <- bs0, s <- bStmts b, writesIt r s ] -> case (left (floatWrite r), left otherWrite) of
    (Just (_, readF, nm), Just (_, readO, _)) | readF /= readO -> if readF then Nothing else nm
    (Just (n, _, nm), Just (m, _, _)) | m <= n -> Nothing
                                      | otherwise -> nm
    (Just (_, _, nm), Nothing) -> nm
    (Nothing, _) -> Nothing
  _ -> Nothing
  where
    first = take 1 (rmRetRegs rm)
    writesIt r s = case s of
      Set w _ -> regName w `elem` rmOverlaps rm r
      Call (Const g) _ _ _ -> ofCallee (fromInteger g) /= Nothing
      _ -> False
    -- without what is dead (flags nobody tests)
    bs = dse LiveCfg { lcRm = rm, lcSigs = [], lcAll = S.empty, lcAtRet = const (S.fromList (concatMap (rmOverlaps rm) (rmRetRegs rm)))
                     , lcCallRd = const S.empty, lcResults = \_ _ -> [], lcUnit = unitBits } bs0
    byStart = M.fromList [ (bStart b, b) | b <- bs ]
    preds = predMap bs
    -- the last write on a way back from a return: how far back it is, and
    -- whether its value is read on the way
    left :: (Stmt -> Maybe (Maybe String, [String])) -> Maybe (Int, Bool, Maybe String)
    left w = listToMaybe [ x | b <- bs, TTRet _ <- [bTerm b], Just x <- [back w (0 :: Int) S.empty S.empty [bStart b]] ]
    back w n seen reads' (a : as) | a `S.member` seen = back w n seen reads' as
                                  | Just b <- M.lookup a byStart =
      let go _ k [] = Left k
          go m k (s : ss) = case w s of
            Just (nm, rs) -> Right (m, any (`S.member` k) rs, nm)
            Nothing -> go (m + 1) (S.union k (S.fromList (stmtNames s))) ss
      in case go n (S.union reads' (S.fromList (termRegs (bTerm b)))) (reverse (bStmts b)) of
           Right x -> Just x
           Left k -> back w (n + length (bStmts b)) (S.insert a seen) k (as ++ M.findWithDefault [] a preds)
    back _ _ _ _ _ = Nothing
    floatWrite r s = case s of
      Set v e | regName v == r -> Just (Just r, rmOverlaps rm r)
              | p : others <- rmSplit rm r -> if regName v == p then Just (Just p, rmOverlaps rm p)
                  -- (a load into part of a register clears the rest)
                  else if regName v `elem` others && not (isZero e) then Just (Just r, rmOverlaps rm r) else Nothing
      Call (Const g) _ _ _ | Just n <- ofCallee (fromInteger g) -> Just (Just n, rmOverlaps rm n)
      _ -> Nothing
    otherWrite s = case s of
      Set v _ | any ((regName v `elem`) . rmOverlaps rm) first -> Just (Nothing, concatMap (rmOverlaps rm) first)
      Call (Const g) _ _ _ | Just _ <- ofCallee (fromInteger g) -> Nothing
      Call {} -> Just (Nothing, concatMap (rmOverlaps rm) first)
      _ -> Nothing
    isZero :: Expr w -> Bool
    isZero e = case e of { Const 0 -> True; _ -> False }

-- | Whether a function may return its argument as it came: the first result
-- register is also an argument register, and nothing in the function
-- changes it (@int f(int a) { return a; }@ is a lone return). Code that
-- never returns, or an address with no code at all, returns nothing.
returnsArgument :: RegModel -> [TBlock] -> Bool
returnsArgument rm bs = case rmRetRegs rm of
  r : _ -> r `elem` rmArgRegs rm && or [ True | TTRet _ <- map bTerm bs ]
             && null [ () | b <- bs, s <- bStmts b, changes r s ]
  []    -> False
  where
    changes r s = case s of
      Set w _      -> regName w `elem` rmOverlaps rm r
      Call _ c _ _ -> any (`elem` rmOverlaps rm r) (callClobbers rm c)
      Todo _ _     -> True
      _            -> False

-- | Which return registers callers read, by the narrowest name: callers
-- that only ever read AL get AL, not ACC.
--
-- The second register of a pair ('pairSecond') is no result on its own: C
-- returns one value in the first result register, and a value in the
-- second only as a half of the pair. (Alone it was printed as the C
-- function's value, which the C puts in the first register.) Read alone
-- after a call to a function that leaves a pair ('leavesPair') it was
-- taken for the pair already ('pairUp'). Read alone after any other, it is
-- what the callee happened to leave there (on the C28x, P the product of a
-- multiplication, read again where a caller passes it on to a call through
-- a pointer): no result. (@pair@: the function leaves a pair; then it is
-- the pair here too.)
normRets :: RegModel -> Bool -> S.Set String -> [String]
normRets rm pair used0 = nub
  [ name
  | c <- rmRetRegs rm ++ rmRareRets rm
  , let rs = [ r | r <- S.toList used, r `elem` rmOverlaps rm c ]
  , not (null rs)
  , let name = case nub rs of
                 [p] | p /= c, p `elem` rmParts rm c -> p
                 _ -> c ]
  where
    used = case (rmPair rm, pairSecond rm) of
      (Just (lo, hi), Just second)
        | has second, let other = if second == lo then hi else lo, not (has other) ->
            if pair then S.insert other used0 else S.filter (`notElem` rmOverlaps rm second) used0
      _ -> used0
    has r = any (`S.member` used0) (rmOverlaps rm r)

names :: Expr w -> [String]
names = map someName . regsOf
