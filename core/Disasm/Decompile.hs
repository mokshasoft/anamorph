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
  , prText
  , decompileNoted
  , decompileAs
  , decompileInSteps
  , decompileInStepsB
  , stackWalkers
  , Work(..)
  , Form(..)
  , Decl(..)
  , analyse
  , Ready(readyProgram)
  , ready
  , frontOfReady
  , decompileFrom
  , functionsOf
  , declaredPointers
  , plainProto
  , callReadsOf
  , websCallRd
  ) where

import qualified Anamorph.Flow.FixCall as FX
import qualified Anamorph.Flow.Frame.Slots.Room as AR (machsNS, slotsAt)
import qualified Anamorph.Flow.Frame.Slots.Widths as AW (regionsVersion)
import qualified Anamorph.Flow.Model.Cfg as AC
import qualified Anamorph.Flow.Pipeline as PL
import           Data.Char (isAlphaNum)
import           Data.List (intercalate, isInfixOf, isPrefixOf, nub, sortOn, stripPrefix)
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe, listToMaybe, mapMaybe)
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed, WordAddressed)
  , Image
  , Isa(isaAsm, isaName, isaSem, isaUnit)
  , Piece(Name, Text)
  , Semantics
  , inImage
  , semLift
  , semRegs
  )
import           Disasm.Decompile.Access (universeE)
import           Disasm.Decompile.Addressed (addressed)
import           Disasm.Decompile.Assembly (Joined(Both), assembly, joined)
import           Disasm.Decompile.Bridge (blockB, blockU, regU)
import           Disasm.Decompile.CFG
  ( BlockOf(bStmts, bTerm)
  , TBlock
  , TTerm(TTIf, TTRet, TTSwitch)
  , checkFunction
  , liftInsns
  , mapTTerm
  )
import           Disasm.Decompile.Cases (casesLook, casesPick)
import           Disasm.Decompile.Checked (checked, plainC)
import           Disasm.Decompile.Declared (declarations, declare)
import           Disasm.Decompile.Flow
  ( LiveCfg(LiveCfg, lcAll, lcAtRet, lcCallRd, lcResults, lcRm, lcSigs, lcUnit)
  , annotateCalls
  , fnCfgA
  , inOrderA
  , liveAfterCalls
  , liveCfgA
  , liveIn
  , modelCfgA
  , rowsOkA
  , someRegOf
  , stmtNames
  , widthsOneOf
  , widthsTwo
  )
import           Disasm.Decompile.Frame
  ( Cell(Cell)
  , Frame
        ( frAtEntry, frBlocks, frEscaped, frIncoming, frLocals, frNote, frRewritten, frSaved,
          frSlotCheck, frSlots, frSpRange )
  , OnStack(OnStack)
  , argEscapes
  , cellsOf
  , framePassS
  , isStackArg
  , laidOut
  , mirrorRegs
  , slotName
  , slotPlain
  , spPrinted
  , stackArg
  , stackSpAt
  )
import           Disasm.Decompile.Front
  ( Front
        ( Front, ftAccesses, ftArgEscapes, ftChecked, ftCode, ftGotos, ftIncoming, ftLiveAtEntry,
          ftLocals, ftNote, ftOnShared, ftPointers, ftSlots, ftSpRange, ftUnsaid, ftWidths )
  )
import           Disasm.Decompile.Pointers
  ( Kind(Floating, Signed, Unsigned)
  , Layout(Layout, loName, loOnly)
  , Place(Global, Var)
  , Solved
  , fromNotes
  , scalarKind
  , solve
  )
import           Disasm.Decompile.Print
  ( Ctx(Ctx)
  , FloatVotes(fvNamed)
  , Globals(gFloatAt, gFloats, gPointers, gSizes, gVotes)
  , Known(knRecords)
  , Record
  , arrayDecls
  , arraysOf
  , called
  , cExprs
  , ctype
  , floatVotes
  , frameExtent
  , frameStorage
  , globalsOf
  , hexA
  , intoStructs
  , knownFrom
  , layoutDecl
  , loadedPointers
  , lowerC
  , passed
  , passedKind
  , placeOf
  , pointedVars
  , pointerFacts
  , pointerType
  , recordDecls
  , recordsIn
  , recordsOf
  , render
  , signVotes
  , stype
  , usedRegs
  , viaPointers
  )
import           Disasm.Decompile.Program
  ( Bounds(Bounds)
  , Program(Program, pFuncs, pHelpers, pPassesInMemory, pRaw, pReached, pSigs, pWhy)
  , Sig
        ( sigCalled, sigClobbers, sigHandler, sigLeaves, sigLeft, sigParams, sigPointers, sigRets,
          sigStack )
  , asUsual
  , buildProgramB
  , objectBounds
  , progFails
  , progSigsU
  , pShared
  , sigOf
  , slotTableOf
  )
import           Disasm.Decompile.Propagate (modeDataflow, propagateAll)
import           Disasm.Decompile.Rename
  ( Refused
  , globalIn
  , identifiers
  , namesFrom
  , rename
  , renameParts
  )
import           Disasm.Decompile.Storage (sepCfgA)
import           Disasm.Decompile.Structure (gotoCounts, structured, sugar)
import           Disasm.Decompile.Tables (boundKept, functionCode)
import           Disasm.Decompile.Webs (splitPointersB)
import           Disasm.IR
  ( BinOp(Add)
  , Control(Declared)
  , Expr(Bin, Const, MemE, RegE)
  , Handler(hdCompiler, hdKeyword, hdReturn)
  , MemSym(MemVar)
  , RegModel
        ( rmAddrBits, rmCallerSave, rmControl, rmDevice, rmFloatReg, rmHandler, rmMemSym, rmPair,
          rmPointerArgs, rmPtrSym, rmRareRets, rmRegs, rmRetRegs, rmSP, rmStackDown, rmVirtual )
  , callClobbers
  , flatModel
  , isPair
  , keptNames
  , pairSecond
  , rmIO
  , rmOverlaps
  , rmSplit
  )
import qualified Disasm.IR.Typed as T
import           Disasm.Notes
  ( FuncNote(fnComment, fnName, fnTypes)
  , GlobalNote(gnComment, gnType)
  , Item(OfGlobal, OfStruct)
  , Notes(nFuncs, nGlobals, nStructs)
  , Type(Pointer, Scalar)
  , Valid
  , checkNotes
  , noNotes
  , scalarBits
  , validNotes
  )
import           Numeric (readHex, showHex)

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
  , prName    :: String         -- ^ the name it is defined with
  , prDecls   :: [Decl]         -- ^ what its text declares first
  , prPointers :: S.Set String  -- ^ its variables that are declared as pointers
  , prBody    :: String         -- ^ and the rest of it
  , prProto   :: [String]       -- ^ its prototype, after the structs it names
  , prVars    :: [String]       -- ^ its parameters and variables, before renaming
  , prCallees :: M.Map String String
                                -- ^ the functions it calls, each with a prototype
                                --   from its registers alone
  , prNames   :: S.Set String   -- ^ the identifiers it uses, before renaming
  , prRefused :: [Refused]      -- ^ names from the notes that could not be given
  , prVia     :: [[(String, Int)]] -- ^ what each call through a pointer passes: the
                                --   arguments' names
  , prInImage :: Either String (String, String)
                                -- ^ for the function put back into its image,
                                --   where no C has the program's stack: what
                                --   declares `stack_` and `stack_sp` instead
                                --   (an array of its own, and its end), or
                                --   why nothing can
  }

-- | A declaration of a global or a struct (or of a CPU register: nothing
-- the notes know), which any other function that uses it has the same.
data Decl = Decl { dcItem :: !(Maybe Item), dcName :: !String, dcText :: !String }

-- | The whole text of one function.
prText :: Printed -> String
prText p = concatMap dcText (prDecls p) ++ prBody p

-- | 'decompileMany' with what a person noted about the image. Types and
-- structs decide how memory is declared and accessed; names come last, on
-- the finished text ("Disasm.Decompile.Rename").
decompileNoted :: Isa -> Image -> Notes -> [Word64] -> Either String [Printed]
decompileNoted = decompileAs AsC

-- | How functions are printed: as C, where C can say what they do and else
-- as assembly, or all as assembly.
data Form = AsC | AsAssembly
  deriving Eq

-- | A part of the work that can be done by itself, to see how long it takes:
-- the analysis of the whole image, or of one function.
data Work = Work
  { wkFunction :: Maybe Word64
  , wkSize     :: Int            -- ^ in instructions
  , wkDone     :: Int            -- ^ evaluated, the work is done
  }

decompileAs :: Form -> Isa -> Image -> Notes -> [Word64] -> Either String [Printed]
decompileAs form isa img notes entries = snd <$> decompileInSteps form isa img notes entries

-- | 'decompileAs', and the work for it in the order it is needed.
decompileInSteps :: Form -> Isa -> Image -> Notes -> [Word64] -> Either String ([Work], [Printed])
decompileInSteps = decompileInStepsB False

-- | 'decompileInSteps', with @--no-object-bounds@ or not:
-- without, a pointer into a frame is taken to stay in its object, except
-- in the callers of a stack walker named in the notes.
decompileInStepsB :: Bool -> Form -> Isa -> Image -> Notes -> [Word64] -> Either String ([Work], [Printed])
decompileInStepsB strict form isa img notes entries =
  decompileFrom prog (frontOfReady isa img prog) form isa img notes entries
  where prog = ready isa img (analyseB (Bounds strict (stackWalkers notes)) isa img entries)

-- | The functions the notes name as stack walkers: they read frames not
-- their own (unwinders, @backtrace@, context switches), which breaks the
-- premise that a pointer stays in its object for their callers.
stackWalkers :: Notes -> S.Set Word64
stackWalkers notes = S.fromList [ a | (a, fn) <- M.toList (nFuncs notes), Just n <- [fnName fn], walker n ]
  where
    walker n = n `elem` ["backtrace", "getcontext", "setcontext", "swapcontext", "makecontext"]
               || any (`isPrefixOf` n) ["_Unwind_", "__gcc_personality", "unw_"]

-- | The analysis of a whole image: the functions in it, these among them,
-- and what each takes and returns.
analyse :: Isa -> Image -> [Word64] -> Program
analyse = analyseB objectBounds

-- | 'analyse' with the premise of object bounds given.
analyseB :: Bounds -> Isa -> Image -> [Word64] -> Program
analyseB bounds isa img entries = maybe (Program S.empty M.empty M.empty M.empty S.empty S.empty M.empty S.empty S.empty) (\sem -> buildProgramB bounds isa sem img entries) (isaSem isa)

-- | An analysis with the program's check done on the functions as they are
-- printed ('ready'), which takes as long as the frames of all of them.
data Ready = Ready
  { readyProgram :: Program
  , readyTwoWays :: S.Set Word64   -- ^ the functions with several results that may
                                   --   be called through a pointer too: they return a
                                   --   struct in C, which is called in another way
                                   --   than the one result of a pointer's type
  } deriving (Read, Show)

-- | The program's check again, of the functions as they are printed (the
-- theorem's okP, Pipeline/FrameWhole.agda: of framePass's third version): if
-- it fails, no frame is step 3's (every frame the shared stack's), as when
-- the analysis's check fails.
ready :: Isa -> Image -> Program -> Ready
ready isa img prog = case isaSem isa of
  Just sem -> Ready (checked' sem) (addressed isa sem (pFuncs prog) img (S.fromList [ f | f <- functionsOf prog, Just s <- [sigOf prog f], "fw_ret " `isPrefixOf` plainProto (semRegs sem) "" s ]))
  Nothing  -> Ready prog S.empty
  where
    checked' sem
      | pReached prog /= pFuncs prog, fails@(_ : _) <- progFails isa sem prog (snd . finalFrameAnn isa sem img prog) =
          prog { pReached = pFuncs prog
               , pWhy = M.union (pWhy prog) (M.fromSet (const ("the program's check failed: " ++ intercalate ", " fails)) (pFuncs prog)) }
      | otherwise = prog

-- | One function up to where the notes come in: nearly all of the work.
frontOfReady :: Isa -> Image -> Ready -> Word64 -> Front
frontOfReady isa img (Ready prog _) entry = case isaSem isa of
  Just sem -> frontOf isa sem img prog entry
  Nothing  -> error ("no decompiler semantics for ISA " ++ isaName isa)

-- | 'decompileInSteps' of functions of an image that is analysed already,
-- each given up to where the notes come in ('frontOfReady', or kept).
decompileFrom :: Ready -> (Word64 -> Front) -> Form -> Isa -> Image -> Notes -> [Word64] -> Either String ([Work], [Printed])
decompileFrom (Ready prog twoWays) front form isa img notes entries = case isaSem isa of
  Nothing  -> Left ("no decompiler semantics for ISA " ++ isaName isa)
  Just _ | e : _ <- filter (not . inImage img) entries -> Left ("0x" ++ showHex e " is not in the image")
  Just _ | e : _ <- filter (`S.notMember` pFuncs prog) entries -> Left ("the analysis was not made for a function at 0x" ++ showHex e "")
  Just sem -> do
    valid <- checkNotes (unitOf isa) notes
    let one  = withNotes isa sem valid prog
        fs   = [ (e, one e (front e)) | e <- entries ]
        -- every function declares a global with the same (widest) size
        gl   = mconcat [ g | (_, (_, g, _)) <- fs ]
        solved = solvedPointers (unitOf isa) (semRegs sem) (validNotes valid) (pSigs prog) gl
        recs   = recordsOf (unitOf isa) (knRecords (knownFrom valid)) gl
        rendered = [ (e, render' gl recs solved) | (e, (_, _, render')) <- fs ]
        -- in assembly, with the C (or why not) for who reads it
        inForm e (proto, decls, body) = let { text = concatMap dcText decls ++ body; whole t = ([], t) } in case (M.lookup e asmOf, M.lookup e unsaid) of
          (Just (Right ls), w) ->
            whole $ "/* Assembly" ++ maybe "" (": " ++) w ++ " */\n" ++ unlines (filter ("sub_" `isInfixOf`) proto ++ ls)
            ++ (if form == AsAssembly then "" else "#if 0  /* as C" ++ maybe "" (const ", which is not all it does") w ++ " */\n" ++ text ++ "#endif\n")
          (Just (Left no), Just w)  -> whole $ "/* TODO: not all the machine code does: " ++ w ++ " (nor as assembly: " ++ no ++ ") */\n" ++ text
          (Just (Left no), Nothing) | form == AsAssembly -> whole $ "/* not as assembly: " ++ no ++ " */\n" ++ text
          _ -> (decls, body)
        unsaid = M.union (M.fromList [ (e, w) | (e, (Just w, _, _)) <- fs ]) (M.fromList [ (e, severalWhy) | e <- entries, e `S.member` twoWays ])
        severalWhy = "it has several results, and may be called through a pointer too, which takes one"
        declared = M.fromList [ (e, ps) | (e, r) <- rendered, let ps = rdPointers r ]
        -- functions that must be printed in one form go together
        asmOf = M.unions [ inOne group | group <- groups (S.fromList (if form == AsAssembly then entries else M.keys unsaid)) ]
        inOne group =
          let ls = M.fromSet (\e -> maybe (Left "not for this CPU") (\a -> assembly isa sem a (pFuncs prog) dataName img e) (isaAsm isa)) group
          in case [ no | Left no <- M.elems ls ] of
               no : _ -> Left no <$ ls
               []     -> ls
        groups todo = case S.minView todo of
          Nothing -> []
          Just (e, more) -> let g = grow (S.singleton e) (S.singleton e) in g : groups (S.difference more g)
        grow have new
          | S.null new = have
          | otherwise  = let next = S.difference (S.unions [ M.findWithDefault S.empty e links | e <- S.toList new ]) have
                         in grow (S.union have next) next
        links = M.fromListWith S.union (concat [ (e, S.singleton g) : [ (g, S.singleton e) | Both _ <- [j] ]
                                               | Just a <- [isaAsm isa], e <- entries, (g, j) <- M.toList (joined isa sem a prog (\f r -> maybe False (S.member r) (M.lookup f declared)) img e), g `elem` entries ])
        dataName a = case rmPtrSym (semRegs sem) (toInteger a) of
          Just (MemVar v) -> Name v
          _               -> Text ("0x" ++ showHex a "")
        printed e r (decls, body) =
          let self = "sub_" ++ hexA e
              names = S.unions (map identifiers (body : map dcText decls))
              (new, refused) = renameParts (namesFrom notes e names) ([self, body] ++ map dcName decls ++ map dcText decls)
              (heads, (dnames, dtexts)) = splitAt (length decls) <$> splitAt 2 new
              named = fst . rename (namesFrom notes e (S.fromList (concatMap (S.toList . identifiers) (rdProto r))))
          in Printed e (concat (take 1 heads)) (zipWith3 Decl (map dcItem decls) dnames dtexts) (rdPointers r) (concat (drop 1 heads)) (map named (rdProto r)) (rdVars r)
                     (M.fromList [ (c, fst (rename (namesFrom notes e (S.singleton c)) p)) | c <- S.toList names, Just p <- [plain c] ]) names refused (rdVia r) (rdInImage r)
        plain c = case stripPrefix "sub_" c of
          Just h | [(g, "")] <- readHex h -> Just (maybe (unseen c) (plainProto (semRegs sem) c) (sigOf prog g))
          _ -> Nothing
        -- not in the image: any arguments, one register of result
        unseen c = ctype (maximum (rmAddrBits rm : [ T.someBits r | n <- take 1 (rmRetRegs rm), Just r <- [M.lookup n (rmRegs rm)] ])) ++ " " ++ c ++ "();"
          where rm = semRegs sem
        -- (calls say what they take, so this asks for every signature)
        analysis = Work Nothing (sum (map instructions (S.toList (pFuncs prog))))
                        (sum [ length (sigParams s ++ sigRets s) | f <- S.toList (pFuncs prog), Just s <- [sigOf prog f] ])
        instructions f = length (liftInsns isa (semLift sem) (pFuncs prog) img f)
        work (e, (w, g, _)) = Work (Just e) (instructions e) (maybe 0 length w + sum (M.elems (gSizes g)))
    pure $ (,) (analysis : map work fs) [ printed e r (inForm e (rdProto r, rdDecls r, rdBody r)) | (e, r) <- rendered ]

-- | What a call reads besides its arguments: the stack pointer and sp0,
-- where the callee's frame starts (the call rule, Flow.Sem.Prog); and an
-- indirect call any slot of the frame (a direct call's stack arguments are
-- explicit). Without the stack pointer, dse took a write of it before a
-- call, read by no statement after, as dead (found proving the call
-- premises from the program's semantics).
-- | What a call reads besides its arguments, for splitPointers (as
-- 'callReadsOf'): the stack pointer and sp0, where its callee's frame
-- starts (sp0 at the stack pointer's width); an indirect one, any slot of
-- the frame, by its bits.
websCallRd :: RegModel -> [(String, Int)] -> T.SomeExpr -> [T.SomeReg]
websCallRd m locals (T.SomeExpr t) = spRegs ++ case t of
  T.Const _ -> []
  _         -> [ T.SomeReg (T.Reg n w) | (n, b) <- locals, Just (T.SomeW w) <- [T.someW b] ]
  where spRegs = [ s | Just n <- [rmSP m], T.SomeReg r <- [someRegOf m n], s <- [T.SomeReg r, T.SomeReg (T.Reg "sp0" (T.regW r))] ]

callReadsOf :: RegModel -> [String] -> T.SomeExpr -> S.Set String
callReadsOf m locals (T.SomeExpr t) = S.union (S.fromList ("sp0" : maybe [] pure (rmSP m))) $ case t of
  T.Const _ -> S.empty
  _         -> S.fromList locals

-- | A prototype that says only which registers: for a function that is
-- called and not printed.
plainProto :: RegModel -> String -> Sig -> String
plainProto rm name s = (if sigHandler s then maybe "" ((++ " ") . hdKeyword) (rmHandler rm) else "") ++ ret ++ " " ++ name ++ "(" ++ (if null ps then "void" else intercalate ", " ps) ++ ");"
  where
    ps = [ typed r ++ " " ++ r | r <- sigParams s ] ++ [ ctype n ++ " " ++ slotName rm c | Cell c n _ <- cellsOf rm (sigStack s) ]
    typed r = stype (passedKind rm r) (maybe (rmAddrBits rm) T.someBits (M.lookup r (rmRegs rm)))
    ret = case sigRets s of
      _ | not (null (sigLeft s)) -> "fw_ret"
      []  -> "void"
      [r] -> typed r
      rs | isPair rm rs -> ctype 64
         | otherwise    -> "fw_ret"

unitOf :: Isa -> Int
unitOf isa = case isaUnit isa of { ByteAddressed -> 8; WordAddressed n -> n }

-- | Which parameters of these functions are declared pointers.
declaredPointers :: [Printed] -> Word64 -> String -> Bool
declaredPointers ps = \f r -> maybe False (S.member r) (M.lookup f known)
  where known = M.fromList [ (prEntry p, prPointers p) | p <- ps ]

-- | The functions found in an image.
functionsOf :: Program -> [Word64]
functionsOf = S.toList . pFuncs

-- | Which variables point to which structs: what all the functions printed
-- say, and a person. A parameter in a register the compiler passes only
-- pointers in is one, whether or not anything says to what: declared a
-- number, C would pass it elsewhere.
solvedPointers :: Int -> RegModel -> Notes -> M.Map Word64 Sig -> Globals -> Solved
solvedPointers unitBits rm notes sigs gl = M.union (solve unitBits (rmDevice rm) said (gPointers gl)) passedSo
  where
    passedSo = M.fromList [ (Var f r, Layout "" 1 M.empty (Just (unitBits, Unsigned)) False False)
                          | not (null (rmPointerArgs rm)), (f, s) <- M.toList sigs, not (sigHandler s), r <- sigParams s, r `elem` rmPointerArgs rm ]
    said = M.fromList ([ (Var f v, l) | (f, fn) <- M.toList (nFuncs notes), (v, n) <- M.toList (fnTypes fn), Just l <- [saidLayout n] ]
                       ++ [ (Global a, l) | (a, g) <- M.toList (nGlobals notes), Just (Pointer n) <- [gnType g], Just l <- [saidLayout n] ])
    saidLayout n = fromNotes n <$> M.lookup n (nStructs notes)

data Rendered = Rendered
  { rdPointers :: S.Set String   -- ^ its variables that are declared as pointers
  , rdVars     :: [String]       -- ^ its parameters and variables
  , rdProto    :: [String]
  , rdDecls    :: [Decl]
  , rdBody     :: String
  , rdVia      :: [[(String, Int)]]
  , rdInImage  :: Either String (String, String)
  }

-- | One function: what it says about the globals it uses; and its
-- prototype and its text, given what all the functions printed say (the
-- globals, and 'solvedPointers').
-- | A function's code with its calls annotated, and its frame
-- (framePass, which frontOf continues from): what the program's
-- check reads ('progFails').
finalFrameAnn :: Isa -> Semantics -> Image -> Program -> Word64 -> ([TBlock], Frame)
finalFrameAnn isa sem img prog entry =
  let rm0      = mirrorRegs (semRegs sem)
      unitBits = unitOf isa
      raw      = maybe id withoutOwn handler (asUsual (pHelpers prog) (functionCode isa sem (pFuncs prog) img entry))
      handler  = if maybe False sigHandler (sigAt entry) then rmHandler rm0 else Nothing
      -- (what the compiler does in every interrupt handler itself)
      withoutOwn h bs = [ b { bStmts = filter (\s -> case s of { T.Intrinsic i -> i `notElem` hdReturn h : hdCompiler h; _ -> True }) (bStmts b) } | b <- bs ]
      ann      = annotateCalls rm0 (fmap sigParams . sigAt) (fmap sigClobbers . sigAt) (maybe [] sigLeaves . sigAt) (maybe [] sigRets . sigAt) raw
      slotsOf (T.SomeExpr t) = case t of
        T.Const g | Just s <- sigAt (fromInteger g) -> OnStack (sigStack s) (sigLeft s)
        -- (through a pointer: what any function of the program reads and
        -- leaves, at each offset the widest, as Program.hs's)
        _         -> OnStack (widestAt (concatMap sigStack sigs)) (widestAt (concatMap sigLeft sigs))
      sigs     = M.elems (pSigs prog)
      widestAt xs = M.toList (M.fromListWith max xs)
      frame    = framePassS (pShared prog) (entry `S.member` pReached prog) (entry `S.member` pRaw prog) rets rm0 { rmRareRets = filter (`elem` rets) (rmRareRets rm0) } unitBits slotsOf (maybe [] sigLeft (sigAt entry)) entry ann
      sigAt    = sigOf prog
      rets     = maybe [] sigRets (sigAt entry)
  in (ann, frame)

-- | One function decompiled up to where the notes come in ("Disasm.Decompile.Front").
frontOf :: Isa -> Semantics -> Image -> Program -> Word64 -> Front
frontOf isa sem img prog entry =
  let rm0      = semRegs sem
      unitBits = unitOf isa
      sigAt    = sigOf prog
      (ann, frame) = finalFrameAnn isa sem img prog entry
      locals   = frLocals frame
      rm       = mirrorRegs rm0
      rets     = maybe [] sigRets (sigAt entry)
      callersKnown = maybe False (\s -> sigCalled s || sigHandler s) (sigAt entry)
      -- (each return given the results: framePass's first step, the Agda's)
      bs1      = frBlocks frame
      seeds    = modeDataflow rm entry bs1
      bs2p     = propagateAll rm entry seeds bs1
      -- the jump tables' cases no path takes dropped, then the blocks no
      -- longer reached: proved (formal/Anamorph/Flow/Pipeline.agda's
      -- preVersion); the analysis gives what each switch keeps
      bs2r     = map blockB (FX.fixBlocks sigsU (map blockU bs2p))
      -- each target's parameters, as the semantics gives a call them
      sigsU    = progSigsU rm prog
      bs2      = map blockB (PL.preVersion (AC.liveCfgOf (modelCfgA rm unitBits) (AC.progFn progBase sigsU (fnCfgA (liveCfg rm bs2r))))
                               (toInteger entry) (boundKept rm entry bs2r) (map blockU bs2r))
      -- what unknown code reads at least: the machine's registers, the
      -- stack pointer and sp0 (each configuration of the pipeline reads
      -- them, so it is named as the semantics': Model/Cfg.agda)
      progBase = S.fromList (keptNames rm ++ M.keys (rmRegs rm))
      callerSave = S.fromList (rmCallerSave rm)
      written  = nub [ T.regName r | b <- bs2, T.Set r _ <- bStmts b ]
      keptAtRet = S.fromList
        -- a machine register (not the core's variables: a flag's copy, a
        -- repeated load's register) the caller may expect kept
        ([ r | r <- written, M.member r (rmRegs rm), not (r `S.member` callerSave), not (rmVirtual rm r)
             , not (M.member r locals), r `notElem` frSaved frame ]
         ++ (if callersKnown then drop 1 rets else [ r | r <- take 1 (rmRetRegs rm), not (any (rmFloatReg rm) rets) ]))
      -- what code the function cannot see may read: the machine's
      -- registers, every one (the program's: each function's
      -- analysis names at least them, Sem.CfgTr's allA), and the frame,
      -- never the core's own variables (a repeated load's register, a
      -- flag's copy); always the stack pointer and sp0, which a callee or
      -- a jump is given
      allRegs bs = S.unions [ S.fromList ("sp0" : maybe [] pure (rmSP rm)), M.keysSet (rmRegs rm)
                            , S.filter (`M.member` locals) (S.fromList (concat [ concatMap stmtNames (bStmts b) ++ [ T.regName r | T.Set r _ <- bStmts b ] | b <- bs ])) ]
      liveCfg m bs = LiveCfg
        { lcRm      = m
        , lcAll     = allRegs bs
        , lcAtRet   = \rs -> S.union keptAtRet (returned rs)
        , lcCallRd  = callReadsOf m (M.keys locals)
        , lcResults = \(T.SomeExpr t) live ->
            let cands = case t of
                  T.Const g -> maybe [] sigRets (sigAt (fromInteger g))
                  -- of a function nobody knows: its first result, or a float,
                  -- or an integer in two registers when the second is read
                  -- (a call by the calling convention changes both)
                  _ | Just (lo, hi) <- rmPair rm, Just second <- pairSecond rm, any (`S.member` live) (rmOverlaps m second) -> [lo, hi]
                    | otherwise -> take 1 (filter (any (`S.member` live) . rmOverlaps m)
                                              (take 1 (rmRetRegs rm) ++ [ part r | r <- rmRetRegs rm, rmFloatReg rm r ]))
                part r = case filter (`S.member` live) (rmSplit rm r) of { [p] -> p; _ -> r }
            in [ someRegOf rm r | r <- cands, any (`S.member` live) (rmOverlaps m r) ]
        , lcUnit    = unitBits
        , lcSigs    = sigsU
        }
      -- the passes keep the graph closed; checked at the structurer
      bs3      = map (stkPrinted rm . placed . declaredArgs . spPrinted tells rm . slotPlain) (closed (oneWidth bsW))
      -- (a call through a register that turned out to hold a function's
      -- address: it was given the stack arguments of every function of the
      -- program, and is printed as a call of that one, with its own)
      declaredArgs b = b { bStmts = map ofCallee (bStmts b) }
      -- (each argument on the stack where C's order of them puts it)
      placed b = b { bStmts = map (laidOut rm (fmap sigStack . sigAt . fromInteger)) (bStmts b) }
      ofCallee s = case s of
        T.Call t@(T.Const g) c as rs | Just sg <- sigAt (fromInteger g) ->
          T.Call t c [ a | a@(T.Arg r _) <- as, not (isStackArg (T.regName r)) || T.regName r `elem` [ stackArg (slotName rm k) | (k, _) <- sigStack sg ] ] rs
        _ -> s
      -- (a function on the shared stack that tells its callees their stack
      -- pointer: its frame escapes, or it calls with `@sp`)
      tells    = pShared prog && (frEscaped frame || or [ True | b <- frBlocks frame, T.Call _ _ args _ <- bStmts b, T.Arg r _ <- args, T.regName r == "@sp" ])
      -- every version of the function at one width per name, the machine's
      -- registers at the model's: the register file the passes are proved
      -- over gives each name one
      versions = regionsV : frRewritten frame : map (map blockU) [ann, frAtEntry frame, frBlocks frame, bs1, bs2p, bs2, bsR, bsC, bsD1, bsD2, bsD3, bsD4, bsD5, bsD6, bsD, bsW]
      -- (and step 3's regions, each its variable at its width, used or not:
      -- the file gives every one of them a width, step 3's link's fitsV)
      regionsV = AW.regionsVersion (maybe [] (\(_, _, (gs, _, _)) -> gs) (frSlotCheck frame))
      oneWidth bs | widthsOneOf rm versions bases && slotsAtTable = bs
                  | otherwise = error ("sub_" ++ hexA entry ++ ": a name at two widths, or a machine register not at its own, or a slot not at its table's: " ++ intercalate "; " (take 5 (widthsTwo rm versions bases)))
      -- each slot the versions name at the width its table gives it
      -- (Frame/Slots/Room.agda: with the program check's progRoomOk, room
      -- in the target's file for each slot a call passes)
      slotsAtTable = AR.slotsAt (slotTableOf rm prog entry frame) machsU versions && AR.machsNS machsU
      machsU = [ regU r | T.SomeReg r <- M.elems (rmRegs rm) ]
      -- which variables are pointers is known from here: those, and those a
      -- person said
      (bsW, ptrs, bases) = splitPointersB rm unitBits (maybe [] sigParams (sigAt entry)) ownName (\g v -> maybe False ((v `elem`) . sigPointers) (sigAt g)) callRd entry sigsU (PL.websTry (rowsOkA cfg) (liveCfgA cfg) rets) bsD
      -- The passes that read a return through what is live are proved given
      -- that every return gives the function's results (check (1),
      -- formal/Anamorph/Flow/Rets.agda, proved in Rets/Sound.agda): the
      -- pipeline runs each where its input passes the check, else the blocks
      -- stay as they are (casesFromTests, at each of its steps).
      -- casesFromTests's driver and dse after it: proved too (Pipeline.agda's
      -- tailVersions), the analysis's choices of switches an input
      (bsD6, bsD) = case map (map blockB) (PL.tailVersions (casesLook cfg) casesPick (rowsOkA cfg) (liveCfgA cfg) rets (toInteger entry) (map blockU bsD5)) of
        [a, b] -> (a, b)
        _ -> error "tailVersions: two versions"
      callRd = websCallRd rm (M.toList locals)
      -- a register or frame slot can be two variables; a CPU control
      -- register and the frame's address are themselves
      ownName v = (M.lookup v locals `orElse` (T.someBits <$> M.lookup v (rmRegs rm))) == Just (rmAddrBits rm) && not (rmIO rm v || v == "sp0" || isStackArg v)
      orElse a b = maybe b Just a
      -- From here on a register name is a C variable: no two overlap. The
      -- calls' results are known first ('dse' records them), and dead
      -- writes are gone, so they ask for no merging.
      -- dse, separation, what is needed of no bit taken out, dse and
      -- foldTemps in the variables' file, the
      -- control passes: the proved pipeline (formal/Anamorph/Flow/Pipeline.agda)
      -- (the registers it takes, and its stack arguments that are used)
      params   = maybe [] sigParams (sigAt entry) ++ [ slotName rm c | s@(c, _) <- maybe [] sigStack (sigAt entry)
                                                                     , s `elem` frIncoming frame || c `elem` M.elems (frSlots frame) ]
      cfgR     = liveCfg rm bs2
      cfgOf bs = liveCfg (flatModel rm) bs
      cfg      = cfgOf bsC
      -- of the model (formal/Anamorph/Flow/Model/Cfg.agda, midCfgOf): each
      -- configuration named as the semantics', reading at unknown code at
      -- least the machine's registers, the stack pointer and sp0
      midCfg   = AC.midCfgOf (modelCfgA rm unitBits) progBase sigsU
                   (fnCfgA cfgR) (sepCfgA rm sigsU params entry) (fnCfgA . cfgOf . map blockB) (rmVirtual rm) (inOrderA rm)
      (bsR, bsC, bsD1, bsD2, bsD3, bsD4, bsD5) = case map (map blockB) (PL.midVersions midCfg rets (toInteger entry) (map blockU bs2)) of
        [a, b, _, c, d, e, f, g] -> (a, b, c, d, e, f, g)
        _ -> error "midVersions: eight versions"
      returned rs = S.fromList [ T.someName x | T.Arg _ e <- rs, x <- T.regsOf e ]
      closed bs = either (\e -> error ("sub_" ++ hexA entry ++ ": " ++ e)) (const bs) (checkFunction bs)
      -- the structurer's tree where it is checked to be the blocks' code
      -- (Checked.hs), else the blocks as they are
      csS      = sugar (structured bs3)
      structOk = checked entry bs3 csS
      csT      = if structOk then csS else plainC bs3
      -- the printer reads the lowered IR
      -- A register read before it is written (the caller's value: the upper
      -- bits around a byte write such as setcc, a callee-saved register
      -- being saved) has no value in C, and a compiler may assume anything
      -- of it. The machine code never depends on those bits, so 0 is as
      -- good as any value, and defined.
      -- So too a register a call may change that is read after it, where
      -- it is not the call's result (the upper bits around a byte write
      -- after the call; the callee leaves it alone, or ignores it as an
      -- argument): its C variable may have no value before (bugs/anamorph.md).
      liveAtEntry = liveIn cfg entry bs3 `S.union` S.fromList
        [ n | (T.Call _ c _ rs, live) <- liveAfterCalls cfg bs3, n <- S.toList live, n `elem` callClobbers rm c
            , all (`notElem` concatMap (rmOverlaps rm) [ T.regName v | T.Res _ v <- rs ]) (rmOverlaps rm n) ]
      blockRegs b = concatMap T.stmtRegs (bStmts b) ++ case bTerm b of
        TTRet as     -> concat [ T.SomeReg r : T.regsOf e | T.Arg r e <- as ]
        TTIf c _ _   -> T.regsOf c
        TTSwitch e _ -> T.regsOf e
        _            -> []
      telling st = case st of { T.Intrinsic t -> "stack_sp = " `isPrefixOf` t; _ -> False }
      -- what the C does not do
      unsaid   = listToMaybe ([ maybe "its stack" id (frNote frame) | null (frAtEntry frame), not (null ann) ]
                              ++ [ t | b <- bs3, T.Todo t _ <- bStmts b ])
      code     = map lowerC csT
  in Front
       { ftCode = code
       , ftGotos = gotoCounts csT
       , ftChecked = structOk
       , ftPointers = ptrs
       , ftLocals = locals
       , ftSlots = S.fromList (M.elems (frSlots frame))
       , ftIncoming = frIncoming frame
       , ftNote = frNote frame
       , ftSpRange = frSpRange frame
       , ftOnShared = frEscaped frame || any telling (concatMap bStmts bs3)
       , ftArgEscapes = argEscapes rm unitBits entry frame
       , ftUnsaid = unsaid
       , ftWidths = M.fromListWith max [ (T.someName x, T.someBits x) | b <- bs3, x <- blockRegs b ]
       , ftLiveAtEntry = liveAtEntry
       , ftAccesses = S.fromList [ (a, n) | MemE (Const a) n <- concatMap universeE (concatMap cExprs code) ]
       }

-- | The rest of it, with the notes: what the function says about the globals
-- it uses; and its prototype and its text, given what all the functions
-- printed say (the globals, and 'solvedPointers').
withNotes :: Isa -> Semantics -> Valid -> Program -> Word64 -> Front -> (Maybe String, Globals, Globals -> [Record] -> Solved -> Rendered)
withNotes isa sem valid prog =
  -- (what is the same for every function, made once)
  let rm0      = semRegs sem
      notes    = validNotes valid
      unitBits = unitOf isa
      rm       = mirrorRegs rm0
      known    = knownFrom valid
      -- a type from the notes settles the sign; the size only where the
      -- code never accesses more ('globals')
      typed = M.fromList [ (v, scalarKind t) | (v, _, t) <- scalars ]
      scalars = [ (v, scalarBits t, t) | (a, g) <- M.toList (nGlobals notes), Just (Scalar t) <- [gnType g]
                                       , Just (MemVar v) <- [rmMemSym rm a (scalarBits t)] ]
      aboutGlobal = M.fromList [ (v, comment c) | (a, g) <- M.toList (nGlobals notes), Just c <- [gnComment g], Just (MemVar v) <- [rmMemSym rm a 8, rmMemSym rm a 16] ]
      -- (a comment cannot end itself)
      comment t = "/* " ++ concat [ if c == '/' && p == '*' then " /" else [c] | (p, c) <- zip (' ' : t) t ] ++ " */"
  in \entry front ->
  let sigAt    = sigOf prog
      handler  = if maybe False sigHandler (sigAt entry) then rmHandler rm0 else Nothing
      -- (no type is narrower than what an address holds: the C28x has no uint8_t)
      stypeHere k = stype k . max unitBits
      ctypeHere = stypeHere Unsigned
      callersKnown = maybe False (\s -> sigCalled s || sigHandler s) (sigAt entry)
      -- the frame's variables as printed (an incoming slot's `stk.c` is
      -- `stk_c`, 'stkPrinted')
      localsP  = M.mapKeys (printedName rm) (ftLocals front)
      cs       = map (intoStructs rm unitBits known) (ftCode front)
      stkSlots = [ (slotName rm c, s) | s@(c, _) <- maybe [] sigStack (sigAt entry)
                                      , s `elem` ftIncoming front || c `S.member` ftSlots front ]
      stkParams = map fst stkSlots
      -- the C's parameters on the stack, and the slot each is, if it is one
      stkCells = cellsOf rm (maybe [] sigStack (sigAt entry))
      ownSlot (Cell c _ slots) = listToMaybe [ nm | (nm, s) <- stkSlots, [s] == slots, fst s == c ]
      cellName c = "args_" ++ showHex c ""
      -- slots kept as memory start with the stack arguments in them
      stkInMemory = [ (nm, c, n) | (nm, s@(c, n)) <- stkSlots, s `elem` ftIncoming front ]
      fillFrame = [ "*(" ++ ctypeHere n ++ " *)(sp0 " ++ (if c < 0 then "- 0x" else "+ 0x") ++ showHex (abs c) (") = " ++ nm ++ ";") | (nm, c, n) <- stkInMemory ]
      params   = maybe [] sigParams (sigAt entry) ++ stkParams
      -- results by name: registers, then those on the stack
      retsOf g = maybe [] (\s -> sigRets s ++ [ stackArg (slotName rm c) | (c, _) <- sigLeft s ]) (sigAt g)
      said = maybe S.empty (M.keysSet . fnTypes) (M.lookup entry (nFuncs notes))
      floats   = floatVotes rm varBits unitBits params [ (g, retsOf g) | c <- cs, g <- called c ++ [entry] ] entry cs
      globals  = let gl = globalsOf rm varBits unitBits known floats cs
                 in gl { gPointers = pointerFacts rm unitBits varBits entry params said (S.union (ftPointers front) said) floats cs
                       , gSizes = M.unionWith max (gSizes gl) (M.fromList [ (v, n) | (v, n, _) <- scalars, M.member v (gSizes gl) ]) }
      -- every name the printed code uses has a width: a frame local, a
      -- register of the function's typed IR (machine registers, the core's
      -- temporaries, flag copies) or one of the register file's (a
      -- parameter, a result)
      widths   = M.unions [ localsP, M.fromList [ (nm, n) | (nm, _, n) <- stkInMemory ]
                          , ftWidths front
                          , M.map T.someBits (rmRegs rm) ]
      -- (sp0 is declared so, 'frameStorage': of the width the typed IR
      -- gives it, the stack pointer's, which on the C28x (16 bits) is not
      -- the address's (22); else of the address's)
      sp0Bits = fromMaybe (rmAddrBits rm) (rmSP rm >>= \sp -> T.someBits <$> M.lookup sp (rmRegs rm))
      varBits v | v == "sp0" = sp0Bits
                | otherwise  = M.findWithDefault (error ("no width for " ++ v)) v widths
      retType  = case retsOf entry of
                   [r]     -> stypeHere (passedKind rm r) (varBits r)
                   []      -> "void"
                   rs | isPair rm rs -> ctypeHere 64
                      | otherwise    -> "fw_ret"
      remarks  = [ comment c | Just c <- [fnComment =<< M.lookup entry (nFuncs notes)] ]
                 ++ [ "/* " ++ n ++ " */" | Just n <- [ftNote front] ]
                 ++ [ "/* the structured form is not checked to be the code's: printed as its blocks */" | not (ftChecked front) ]
                 ++ [ "/* no direct callers (interrupt handler or called through a pointer): return value unknown */"
                    | not callersKnown ]
      used'    = usedRegs cs
      -- a frame whose address escapes stays memory: give it storage
      frameDecl
        | pShared prog = sharedDecl
        | otherwise = frameStorage sp0Bits unitBits (rmStackDown rm) (ftSpRange front) inMemory
      inMemory = [ MemE (Bin Add (RegE "sp0") (Const (c `mod` 2 ^ (64 :: Int)))) n | (_, c, n) <- stkInMemory ] ++ concatMap cExprs cs
      -- In its image the function is called by machine code and calls
      -- machine code, which have the machine's stack: what it takes and
      -- passes on the stack are C's arguments, and its frame is an array of
      -- its own, where the shared stack's pointer starts. But where an
      -- address of its incoming arguments escapes (`va_arg` walks over
      -- them), or the frame is not known to be all it reaches, they would
      -- have to lie beside that array: no C says so.
      -- (The array has all of the frame the code allocates and its stack
      -- arguments, whether or not this analysis keeps them in memory: the C
      -- may be of one that did, before a function near it was replaced.)
      inImage
        | entry `S.member` pRaw prog = Left "its frame is only known as a part of the program's stack"
        | ftArgEscapes front = Left "an address of its stack arguments escapes (as in a function with any number of them): C has no frame beside them"
        | entry `S.member` pPassesInMemory prog = Left "it calls a function that takes its arguments from the stack by their address (as one with any number of them does): C does not say where they are"
        | otherwise = case frameStorage (rmAddrBits rm) unitBits (rmStackDown rm) (ftSpRange front)
                             (RegE "sp0" : [ MemE (Bin Add (RegE "sp0") (Const (c `mod` 2 ^ (64 :: Int)))) n | (_, (c, n)) <- stkSlots ] ++ inMemory) of
            [array, sp0] -> Right (array, addrT ++ " stack_sp" ++ drop (length (addrT ++ " sp0")) sp0)
            _            -> Left "its frame is not known"
        where addrT = ctype (rmAddrBits rm)
      -- The program's stack is the shared stack, laid out as the machine's:
      -- the stack pointer on entry is what the caller
      -- set (each call is told its callee's), a frame whose address escapes
      -- is there, and every other frame's slots are C variables.
      sharedDecl
        | ftOnShared front =
            [ "extern uint" ++ show unitBits ++ "_t stack_[];"
            , "extern volatile " ++ ctype (rmAddrBits rm) ++ " stack_sp;"
            , ctype sp0Bits ++ " sp0 = stack_sp;  /* the stack pointer on entry, on the shared stack: "
                ++ M.findWithDefault "not its frame, it tells a callee on it where that one's starts" entry (pWhy prog) ++ " */"
            -- past the whole frame, as the machine's stack pointer is at
            -- its farthest: what interrupts it (or what it calls before it
            -- says where) is beyond it
            , stackSpAt (if rmStackDown rm then fst extent else snd extent) ++ ";" ]
        | otherwise = []
      extent = frameExtent unitBits (ftSpRange front)
                 ([ MemE (Bin Add (RegE "sp0") (Const (c `mod` 2 ^ (64 :: Int)))) n | (_, c, n) <- stkInMemory ] ++ concatMap cExprs cs)
      -- given what all the functions printed say of the globals
      rendered gl recs solved = Rendered (M.keysSet pointers) variables proto declared1 body
                             (viaPointers cs) inImage
        where
          -- (those whose address is all that is used here, as their first unit)
          sizes = M.unionWith max (gSizes gl) pointed
          pointed = M.fromList [ (v, unitBits) | v <- pointedVars rm unitBits known (`M.member` pointers) (\g v -> M.member (Var g v) solved) cs ]
          -- (where another function uses one inside a struct's field as a
          -- variable of its own, here it is that field)
          own   = declare (S.union (M.keysSet (gSizes globals)) (M.keysSet pointed)) sizes
          ctx   = Ctx rm own unitBits arrays recs kinds floatAt (ftGotos front) varBits retsOf pointers loaded (\g v -> M.lookup (Var g v) solved) (`S.member` pFuncs prog) known [] Nothing
          loaded e = placeOf rm entry (`M.member` pointers) e >>= (`M.lookup` solved)
          pointers = M.fromList [ (v, l) | (Var f v, l) <- M.toList solved, f == entry ]
          -- declared signed: the variables mostly read that way
          signed = S.filter (not . rmIO rm) $ M.keysSet $ M.filter (> 0) $
                      M.union (gVotes gl) (M.withoutKeys (fst (signVotes rm varBits cs)) (M.keysSet (sizes)))
          -- declared as floats: the variables mostly used so; but a parameter by
          -- the calling convention alone, which is all its callers know
          floating = S.filter (\v -> not (rmIO rm v) && not (M.member v pointers)) $ S.union (S.fromList (filter ((== Floating) . passedKind rm) params)) $
                        S.filter (`notElem` params) $ M.keysSet $ M.filter (> 0) $ M.union (M.filterWithKey (\v _ -> M.findWithDefault 8 v (sizes) `elem` [32, 64]) (gFloats gl))
                                                             (M.withoutKeys (fvNamed floats) (M.keysSet (sizes)))
          floatAt = M.keysSet (M.filter (> 0) (gFloatAt gl))
          kinds = M.unions [typed, M.fromSet (const Floating) floating, M.fromSet (const Signed) signed]
          typeOf v = stypeHere (M.findWithDefault Unsigned v kinds) :: Int -> String
          arrays = arraysOf rm unitBits known recs (concatMap cExprs cs)
          sig   = maybe "" ((++ " ") . hdKeyword) handler ++ retType ++ " sub_" ++ hexA entry ++ "("
                     ++ (if null params && null stkCells then "void" else intercalate ", " ([ declared r | r <- params, r `notElem` stkParams ] ++ map cellParam stkCells))
                     ++ ")"
          -- (a word of the stack that is no slot of its own: one that is
          -- not read, or read in parts, each taken out of it)
          cellParam cell@(Cell c n _)
            | Just r <- ownSlot cell = declared r
            | otherwise              = ctypeHere n ++ " " ++ cellName c
          fromCells = [ declared r ++ " = " ++ castTo r ++ "(" ++ intercalate " | " parts ++ ");"
                      | (r, (c, n)) <- stkSlots, r `notElem` mapMaybe ownSlot stkCells
                      , let parts = [ if p <= c then "(" ++ cellName p ++ " >> " ++ show (8 * (c - p)) ++ ")"
                                      else "((uint64_t)" ++ cellName p ++ " << " ++ show (8 * (p - c)) ++ ")"
                                    | Cell p _ slots <- stkCells, (c, n) `elem` slots ] ]
          castTo r = if M.member r pointers then "(void *)(uintptr_t)" else "(" ++ typeOf r (varBits r) ++ ")"
          declared r = maybe (typeOf r (varBits r) ++ " ") pointerType (M.lookup r pointers) ++ r
          decls = [ declared v ++ (if v `S.member` ftLiveAtEntry front then " = 0;" else ";") | v <- M.keys localsP, v `S.member` used'
                                                , v `notElem` stkParams ]
          -- registers used as variables, by width
          regVars = [ (typeOf r (varBits r), r) | r <- S.toList used', not (M.member r pointers), r `notElem` params, not (M.member r localsP)
                                           , r /= "sp0", not (rmIO rm r), all (\c -> c == '_' || isAlphaNum c) r ]
          regDecls = [ t ++ " " ++ intercalate ", " [ r ++ (if r `S.member` ftLiveAtEntry front then " = 0" else "")
                                                           | (t', r) <- regVars, t' == t ] ++ ";"
                     | t <- nub (sortOn (\t -> (length t, t)) (map fst regVars)) ]
            ++ [ declared r ++ (if r `S.member` ftLiveAtEntry front then " = 0;" else ";") | r <- M.keys pointers, r `S.member` used', r `notElem` params, not (M.member r localsP) ]
          -- (all volatile: the text of one function cannot tell what an
          -- interrupt handler or another task changes)
          variables = S.toList (S.unions [ S.fromList (params ++ stkParams ++ map snd regVars)
                                         , S.intersection used' (S.union (M.keysSet localsP) (M.keysSet pointers)) ])
          declared1 = [ Decl (ofGlobal g) g (unlines ["extern volatile " ++ typeOf g n ++ " " ++ g ++ ";" ++ maybe "" (' ' :) (M.lookup g aboutGlobal)]) | (g, n) <- declarations own ]
                 -- a CPU control register is the machine's, not the function's
                 ++ [ Decl Nothing r (unlines [d]) | r <- S.toList used', Just (Declared d) <- [rmControl rm r] ]
                 ++ macros (recordDecls unitBits floatAt (recordsIn rm unitBits recs (concatMap cExprs cs) (concatMap (render ctx 0) cs)))
                 ++ macros (arrayDecls known floatAt arrays)
                 ++ [ Decl (Just (OfStruct (loName l))) (loName l) (unlines d) | l <- nub (M.elems pointers ++ mapMaybe loaded (loadedPointers rm cs) ++ [ l | c <- cs, (g, v) <- passed c, Just l <- [M.lookup (Var g v) (solved)] ]), d@(_ : _) <- [layoutDecl unitBits l] ]
          ofGlobal n = (\(_, a, _) -> OfGlobal a) <$> globalIn n
          macros ds = [ Decl (ofGlobal n) n (unlines [d]) | d <- ds, n <- take 1 (drop 1 (words d)) ]
          body  = unlines $ remarks ++ [sig, "{"]
                 ++ map ("    " ++) (regDecls ++ decls ++ fromCells ++ frameDecl ++ fillFrame
                                    ++ [ "" | not (null (regDecls ++ decls ++ frameDecl)) ]
                                    ++ concatMap (render ctx 0) cs)
                 ++ ["}"]
          -- (a struct a parameter points to is defined in each text that uses it)
          proto = nub [ "struct " ++ loName l ++ ";" | r <- params, Just l <- [M.lookup r pointers], loOnly l == Nothing ] ++ [ sig ++ ";" ]
  in (ftUnsaid front, globals, rendered)

-- | The printer's name of an incoming slot's variable: `stk.c` in the IR
-- (as a call names the slot: the callee's entry binds it, Enter's ArgsIn),
-- `stk_c` in C. A call's arguments and a return's values keep their
-- registers' names (the printer reads those by 'paramName').
-- And of a flag that is a variable of its own, as one a function gives back
-- is where it is called: `cc.b` is `cc_b`.
printedName :: RegModel -> String -> String
printedName rm n = if isStackArg n || rmVirtual rm n then map (\ch -> if ch == '.' then '_' else ch) n else n

stkPrinted :: RegModel -> TBlock -> TBlock
stkPrinted rm b = b { bStmts = map st (bStmts b), bTerm = mapTTerm (T.mapExpr ex) (bTerm b) }
  where
    nm :: T.Reg w -> T.Reg w
    nm r = r { T.regName = printedName rm (T.regName r) }
    ex :: T.Expr v -> T.Expr v
    ex e = case e of { T.RegE r -> T.RegE (nm r); _ -> e }
    st s = case T.mapStmtExprs (T.mapExpr ex) s of
      T.Set r e        -> T.Set (nm r) e
      T.Call t c as rs -> T.Call t c as [ T.Res m (nm v) | T.Res m v <- rs ]
      s'               -> s'
