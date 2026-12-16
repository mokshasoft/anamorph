-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE GADTs, RankNTypes, ScopedTypeVariables #-}
-- | Demand-driven decompiler: lift a function to IR, build a control-flow
-- graph, recover the stack frame, propagate copies, remove dead code,
-- recover structure (loops, if/else, && / ||, switch) and emit C.
-- Shapes the structurer does not prove stay labelled @goto@: always
-- correct, just less sugar. Nothing is guessed: unmodelled instructions
-- stay @/* TODO */@.
--
-- Everything CPU-specific comes from the ISA plugin ('Semantics': the
-- lifter and the 'RegModel'); this module and Disasm.Decompile.* know no
-- CPU.
module Disasm.Decompile
  ( decompileFunc
  , decompileMany
  , Printed(..)
  , decompileNoted
  , functionsOf
  ) where

import           Data.Char (isAlphaNum)
import           Data.List (intercalate, nub, sortOn)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Type.Equality ((:~:)(Refl), testEquality)
import           Data.Word (Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed, WordAddressed)
  , Image
  , Isa(isaName, isaSem, isaUnit)
  , Semantics
  , semLift
  , semRegs
  )
import           Disasm.Decompile.CFG
  ( BlockOf(bStmts, bTerm)
  , TTerm(TTIf, TTRet, TTSwitch)
  , checkFunction
  , functionBlocks
  , linkReturns
  )
import           Disasm.Decompile.Cases (casesFromTests)
import           Disasm.Decompile.Flow
  ( LiveCfg(LiveCfg, lcAll, lcAtRet, lcCallRd, lcKeep, lcResults, lcRm)
  , annotateCalls
  , boundSwitches
  , constBranches
  , dse
  , foldConds
  , foldTemps
  , liveIn
  , liveIns
  , pruneUnreachable
  , someRegOf
  , stmtNames
  , threadJumps
  )
import           Disasm.Decompile.Frame
  ( Frame(frBlocks, frIncoming, frLocals, frNote, frSaved, frSlots, frSpRange)
  , framePass
  , isStackArg
  , slotName
  )
import           Disasm.Decompile.Print
  ( Ctx(Ctx)
  , Globals(gSizes, gVotes)
  , arrayDecls
  , arraysOf
  , cExprs
  , ctype
  , frameStorage
  , globalsOf
  , hexA
  , intoStructs
  , ioRead
  , lowerC
  , recordDecls
  , recordsIn
  , recordsOf
  , render
  , signVotes
  , structRecords
  , stype
  , usedRegs
  )
import           Disasm.Decompile.Program
  ( Program(pFuncs)
  , Sig(sigCalled, sigClobbers, sigLeaves, sigParams, sigRets, sigStack)
  , buildProgram
  , sigOf
  )
import           Disasm.Decompile.Propagate (modeDataflow, propagateAll)
import           Disasm.Decompile.Rename (Refused, identifiers, namesFrom, rename)
import           Disasm.Decompile.Storage (separate)
import           Disasm.Decompile.Structure (gotoCounts, structured, sugar)
import           Disasm.IR
  ( BinOp(Add)
  , Expr(Bin, Const, MemE, RegE)
  , MemSym(MemVar)
  , RegModel(rmArgRegs, rmCallerSave, rmIO, rmMemSym, rmRegs, rmRetRegs, rmStackDown, rmVirtual)
  , flatModel
  , rmOverlaps
  )
import qualified Disasm.IR.Lower as Lo
import qualified Disasm.IR.Typed as T
import           Disasm.Notes
  ( FuncNote(fnComment)
  , GlobalNote(gnComment, gnType)
  , Notes(nFuncs, nGlobals)
  , Type(Scalar)
  , Valid
  , checkNotes
  , noNotes
  , scalarBits
  , scalarSigned
  , validNotes
  )
import           Numeric (showHex)

-- ---------------------------------------------------------------------------
-- Entry points
-- ---------------------------------------------------------------------------

decompileFunc :: Isa -> Image -> Word64 -> Either String String
decompileFunc isa img entry = fmap (snd . head) (decompileMany isa img [entry])

-- | Decompile several functions sharing one whole-image analysis.
decompileMany :: Isa -> Image -> [Word64] -> Either String [(Word64, String)]
decompileMany isa img entries = map (\p -> (prEntry p, prText p)) <$> decompileNoted isa img noNotes entries

-- | A function's C with the notes in it.
data Printed = Printed
  { prEntry   :: !Word64
  , prText    :: String
  , prNames   :: S.Set String   -- ^ the identifiers it uses, before renaming
  , prRefused :: [Refused]      -- ^ names from the notes that could not be given
  }

-- | 'decompileMany' with what a person noted about the image. Types and
-- structs decide how memory is declared and accessed; names come last, on
-- the finished text ("Disasm.Decompile.Rename").
decompileNoted :: Isa -> Image -> Notes -> [Word64] -> Either String [Printed]
decompileNoted isa img notes entries = case isaSem isa of
  Nothing  -> Left ("no decompiler semantics for ISA " ++ isaName isa)
  Just sem -> do
    valid <- checkNotes (unitOf isa) notes
    let prog = buildProgram isa sem img entries
        fs   = [ (e, decompileWith isa sem img valid prog e) | e <- entries ]
        -- every function declares a global with the same (widest) size
        gl   = mconcat [ g | (_, (g, _)) <- fs ]
        printed e text =
          let names = identifiers text
              (text', refused) = rename (namesFrom notes e names) text
          in Printed e text' names refused
    pure [ printed e (render' gl) | (e, (_, render')) <- fs ]

unitOf :: Isa -> Int
unitOf isa = case isaUnit isa of { ByteAddressed -> 8; WordAddressed n -> n }

-- | The functions found in an image (besides the ones asked for).
functionsOf :: Isa -> Image -> [Word64] -> [Word64]
functionsOf isa img entries = maybe [] (\sem -> S.toList (pFuncs (buildProgram isa sem img entries))) (isaSem isa)

-- | One function: what it says about the globals it uses, and its text,
-- given what all the functions printed say.
decompileWith :: Isa -> Semantics -> Image -> Valid -> Program -> Word64 -> (Globals, Globals -> String)
decompileWith isa sem img valid prog entry =
  let rm0      = semRegs sem
      notes    = validNotes valid
      unitBits = unitOf isa
      raw      = linkReturns rm0 (functionBlocks isa (semLift sem) (pFuncs prog) img entry)
      sigAt    = sigOf prog
      ann      = map (annotateCalls rm0 (fmap sigParams . sigAt) (fmap sigClobbers . sigAt) (maybe [] sigLeaves . sigAt)) raw
      slotsOf (T.SomeExpr t) = case t of
        T.Const g -> maybe [] sigStack (sigAt (fromInteger g))
        _         -> []
      frame    = framePass rm0 unitBits slotsOf entry ann
      locals   = frLocals frame
      rm       = rm0
      rets     = maybe [] sigRets (sigAt entry)
      callersKnown = maybe False sigCalled (sigAt entry)
      bs1      = [ case bTerm b of
                     TTRet _ -> b { bTerm = TTRet [ T.Arg r (T.RegE r) | n <- take 4 rets, T.SomeReg r <- [someRegOf rm n] ] }
                     _       -> b
                 | b <- frBlocks frame ]
      seeds    = modeDataflow rm entry bs1
      bs2      = pruneUnreachable entry (boundSwitches (map resolved (propagateAll rm entry seeds bs1)))
      -- an indirect call whose target propagation made constant gets the
      -- callee's real parameters instead of the heuristic argument list
      resolved b = b { bStmts = map fixCall (bStmts b) }
      fixCall (T.Call t@(T.Const g) ks args res)
        | Just ps <- sigParams <$> sigAt (fromInteger g)
        , let names = [ T.regName a | T.Arg a _ <- args ]
        , not (all (`elem` ps) names && length ps == length args) =
            T.Call t ks ([ argFor r args | n <- ps, T.SomeReg r <- [someRegOf rm n] ]
                         ++ [ a | a@(T.Arg r _) <- args, isStackArg (T.regName r) ]) res
      fixCall s = s
      callerSave = S.fromList (rmCallerSave rm)
      written  = nub [ T.regName r | b <- bs2, T.Set r _ <- bStmts b ]
      keptAtRet = S.fromList
        -- a machine register (not the core's variables: a flag's copy, a
        -- repeated load's register) the caller may expect kept
        ([ r | r <- written, M.member r (rmRegs rm), not (r `S.member` callerSave), not (rmVirtual rm r)
             , not (M.member r locals), r `notElem` frSaved frame ]
         ++ (if callersKnown then drop 1 rets else take 1 (rmRetRegs rm)))
      -- what code the function cannot see may read: the machine's
      -- registers and the frame, never the core's own variables (a
      -- repeated load's register, a flag's copy)
      allRegs bs = S.filter (\r -> M.member r (rmRegs rm) || M.member r locals) $
                 S.fromList (concat [ concatMap stmtNames (bStmts b) ++ [ T.regName r | T.Set r _ <- bStmts b ] | b <- bs ]
                             ++ rmRetRegs rm ++ rmArgRegs rm ++ rmCallerSave rm)
      liveCfg m bs = LiveCfg
        { lcRm      = m
        , lcAll     = allRegs bs
        , lcAtRet   = \rs -> S.union keptAtRet (returned rs)
        , lcCallRd  = \(T.SomeExpr t) -> case t of
            -- a direct call's stack arguments are explicit; an indirect
            -- call may read any slot of the frame
            T.Const _ -> S.empty
            _         -> S.fromList (M.keys locals)
        , lcResults = \(T.SomeExpr t) live ->
            let cands = case t of
                  T.Const g -> retsOf (fromInteger g)
                  _         -> take 1 (rmRetRegs rm)
            in [ someRegOf rm r | r <- cands, any (`S.member` live) (rmOverlaps m r) ]
        , lcKeep    = \(T.SomeExpr e) -> ioRead rm unitBits (Lo.exact e)
        }
      -- the passes keep the graph closed; checked at the structurer
      bs3      = closed (dse cfg (casesFromTests (liveIns cfg) entry (foldConds entry (threadJumps entry (constBranches entry (foldTemps cfg (dse cfg bsC)))))))
      -- From here on a register name is a C variable: no two overlap. The
      -- calls' results are known first ('dse' records them), and dead
      -- writes are gone, so they ask for no merging.
      bsR      = dse cfgR bs2
      cfgR     = liveCfg rm bs2
      bsC      = separate rm params (liveIns cfgR { lcAtRet = returned } bsR) entry bsR
      cfg      = liveCfg (flatModel rm) bsC
      returned rs = S.fromList [ T.someName x | T.Arg _ e <- rs, x <- T.regsOf e ]
      closed bs = either (\e -> error ("sub_" ++ hexA entry ++ ": " ++ e)) (const bs) (checkFunction bs)
      csT      = sugar (structured bs3)
      used     = gotoCounts csT
      -- the printer reads the lowered IR
      cs       = map (intoStructs unitBits structs . lowerC) csT
      structs  = structRecords valid
      recs     = recordsOf unitBits structs
      stkSlots = [ (slotName rm c, s) | s@(c, _) <- maybe [] sigStack (sigAt entry)
                                      , s `elem` frIncoming frame || c `elem` M.elems (frSlots frame) ]
      stkParams = map fst stkSlots
      -- slots kept as memory start with the stack arguments in them
      stkInMemory = [ (nm, c, n) | (nm, s@(c, n)) <- stkSlots, s `elem` frIncoming frame ]
      fillFrame = [ "*(" ++ ctype n ++ " *)(sp0 " ++ (if c < 0 then "- 0x" else "+ 0x") ++ showHex (abs c) (") = " ++ nm ++ ";") | (nm, c, n) <- stkInMemory ]
      params   = maybe [] sigParams (sigAt entry) ++ stkParams
      retsOf g = maybe [] sigRets (sigAt g)
      ctx gl   = Ctx rm (gSizes gl) unitBits (arrays gl) (recs gl) (signed gl) used varBits retsOf
      -- declared signed: the variables mostly read that way
      signed gl = (`S.difference` S.fromList [ v | (v, False) <- M.toList typed ]) . S.union (S.fromList [ v | (v, True) <- M.toList typed ]) $
                  S.filter (not . rmIO rm) $ M.keysSet $ M.filter (> 0) $
                  M.union (gVotes gl) (M.withoutKeys (signVotes rm varBits cs) (M.keysSet (gSizes gl)))
      -- a type from the notes settles the sign; the size only where the
      -- code never accesses more ('globals')
      typed = M.fromList [ (v, scalarSigned t) | (v, _, t) <- scalars ]
      scalars = [ (v, scalarBits t, t) | (a, g) <- M.toList (nGlobals notes), Just (Scalar t) <- [gnType g]
                                       , Just (MemVar v) <- [rmMemSym rm a (scalarBits t)] ]
      typeOf gl v = stype (v `S.member` signed gl) :: Int -> String
      arrays gl = arraysOf rm unitBits (recs gl) (concatMap cExprs cs)
      globals  = let gl = globalsOf rm varBits unitBits cs
                 in gl { gSizes = M.unionWith max (gSizes gl) (M.fromList [ (v, n) | (v, n, _) <- scalars, M.member v (gSizes gl) ]) }
      -- every name the printed code uses has a width: a frame local, a
      -- register of the function's typed IR (machine registers, the core's
      -- temporaries, flag copies) or one of the register file's (a
      -- parameter, a result)
      widths   = M.unions [ locals, M.fromList [ (nm, n) | (nm, _, n) <- stkInMemory ]
                          , M.fromListWith max [ (T.someName x, T.someBits x) | b <- bs3, x <- blockRegs b ]
                          , M.map T.someBits (rmRegs rm) ]
      blockRegs b = concatMap T.stmtRegs (bStmts b) ++ case bTerm b of
        TTRet as     -> concat [ T.SomeReg r : T.regsOf e | T.Arg r e <- as ]
        TTIf c _ _   -> T.regsOf c
        TTSwitch e _ -> T.regsOf e
        _            -> []
      varBits v | v == "sp0" = 64
                | otherwise  = M.findWithDefault (error ("no width for " ++ v)) v widths
      retType  = case rets of
                   [r]     -> ctype (varBits r)
                   []      -> "void"
                   _       -> "fw_ret"
      sig gl   = retType ++ " sub_" ++ hexA entry ++ "("
                 ++ (if null params then "void" else intercalate ", " [ typeOf gl r (varBits r) ++ " " ++ r | r <- params ])
                 ++ ")"
      aboutGlobal = M.fromList [ (v, comment c) | (a, g) <- M.toList (nGlobals notes), Just c <- [gnComment g], Just (MemVar v) <- [rmMemSym rm a 8, rmMemSym rm a 16] ]
      -- (a comment cannot end itself)
      comment t = "/* " ++ concat [ if c == '/' && p == '*' then " /" else [c] | (p, c) <- zip (' ' : t) t ] ++ " */"
      remarks  = [ comment c | Just c <- [fnComment =<< M.lookup entry (nFuncs notes)] ]
                 ++ [ "/* " ++ n ++ " */" | Just n <- [frNote frame] ]
                 ++ [ "/* no direct callers (interrupt handler or called through a pointer): return value unknown */"
                    | not callersKnown ]
      used'    = usedRegs cs
      decls gl = [ typeOf gl v n ++ " " ++ v ++ (if v `S.member` liveAtEntry then " = 0;" else ";") | (v, n) <- sortOn fst (M.toList locals), v `S.member` used'
                                            , v `notElem` stkParams ]
      -- registers used as variables, by width
      regVars gl = [ (typeOf gl r (varBits r), r) | r <- S.toList used', r `notElem` params, not (M.member r locals)
                                       , r /= "sp0", not (rmIO rm r), all (\c -> c == '_' || isAlphaNum c) r ]
      -- A register read before it is written (the caller's value: the upper
      -- bits around a byte write such as setcc, a callee-saved register
      -- being saved) has no value in C, and a compiler may assume anything
      -- of it. The machine code never depends on those bits, so 0 is as
      -- good as any value, and defined.
      liveAtEntry = liveIn cfg entry bs3
      regDecls gl = [ t ++ " " ++ intercalate ", " [ r ++ (if r `S.member` liveAtEntry then " = 0" else "")
                                                       | (t', r) <- regVars gl, t' == t ] ++ ";"
                 | t <- nub (sortOn (\t -> (length t, t)) (map fst (regVars gl))) ]
      -- a frame whose address escapes stays memory: give it storage
      frameDecl = frameStorage unitBits (rmStackDown rm) (frSpRange frame)
                    ([ MemE (Bin Add (RegE "sp0") (Const (c `mod` 2 ^ (64 :: Int)))) n | (_, c, n) <- stkInMemory ] ++ concatMap cExprs cs)
      text gl  = unlines $ [ "extern " ++ typeOf gl g n ++ " " ++ g ++ ";" ++ maybe "" (' ' :) (M.lookup g aboutGlobal) | (g, _) <- M.toList (gSizes globals)
                           , let n = M.findWithDefault 8 g (gSizes gl) ]
             -- a CPU control register is the machine's, not the function's
             ++ [ "extern volatile " ++ ctype (varBits r) ++ " " ++ r ++ ";" | r <- S.toList used', rmIO rm r ]
             ++ recordDecls unitBits (recordsIn rm unitBits (recs gl) (concatMap cExprs cs))
             ++ arrayDecls (arrays gl)
             ++ remarks ++ [sig gl, "{"]
             ++ map ("    " ++) (regDecls gl ++ decls gl ++ frameDecl ++ fillFrame
                                ++ [ "" | not (null (regDecls gl ++ decls gl ++ frameDecl)) ]
                                ++ concatMap (render (ctx gl) 0) cs)
             ++ ["}"]
  in (globals, text)

-- | The argument passed in a register, or the register itself.
argFor :: forall w. T.Reg w -> [T.Arg] -> T.Arg
argFor r args = case [ e | a <- args, Just e <- [sameArg a] ] of
  (e : _) -> T.Arg r e
  []      -> T.Arg r (T.RegE r)
  where
    sameArg :: T.Arg -> Maybe (T.Expr w)
    sameArg (T.Arg r' e)
      | T.regName r' == T.regName r, Just Refl <- testEquality (T.regW r) (T.widthOf e) = Just e
      | otherwise = Nothing

