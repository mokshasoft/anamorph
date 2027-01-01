-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | A whole function as assembly in a C file, for what C cannot say: one
-- that changes stacks, or has an instruction that is not lifted.
--
-- The code is printed as its bits, so nothing depends on how an assembler
-- would encode it, with the instructions' text beside them. Jumps within
-- the function stay right as it stays in one piece; what leads out of it
-- goes by name, as the code moves. A function this cannot be done for is
-- refused ('Left'), never printed wrong.
module Disasm.Decompile.Assembly
  ( assembly
  , conventional
  , Joined(..)
  , joined
  , byLinkCalls
  , instructionsOf
  ) where

import           Control.Monad (when)
import           Data.List (nub)
import qualified Data.Map.Strict as M
import           Data.Maybe (mapMaybe)
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Core
  ( AsmStyle(OneStatement, PerLine)
  , Assembler
        ( asConstants, asEnd, asEntry, asInsn, asOutside, asPassed, asPrologue, asStyle, asUnits )
  , Image(imgRead)
  , Instruction(insnAddr, insnUnits)
  , Isa(isaFormat)
  , Passed(Passed)
  , Piece(Name, Text)
  , Semantics
  , Target(Here, There)
  , semLift
  , semRegs
  , unitAt
  )
import           Disasm.Decompile.CFG
  ( BlockOf(bStart, bStmts)
  , CfgStmt(targetOf)
  , TBlock
  , functionBlocks
  , liftInsns
  )
import           Disasm.Decompile.Flow
  ( LiveCfg(LiveCfg, lcAll, lcAtRet, lcCallRd, lcResults, lcRm, lcSigs, lcUnit)
  , annotateCalls
  , liveAfterCalls
  )
import           Disasm.Decompile.Frame (Cell(Cell), cellsOf, slotName)
import           Disasm.Decompile.Program
  ( Program(pFuncs, pHelpers)
  , Sig(sigClobbers, sigLeaves, sigLeft, sigParams, sigRets, sigStack)
  , asUsual
  , sigOf
  )
import           Disasm.Decompile.Tables (functionCode)
import           Disasm.IR
  ( RegModel
        ( rmCallerSave, rmCallPush, rmFloatReg, rmModes, rmModesAtCalls, rmRareRets, rmRegs,
          rmRetRegs, rmSP, rmStackDown, rmVirtual )
  , isPair
  , linked
  , rmOverlaps
  )
import           Disasm.IR.Typed (someBits)
import qualified Disasm.IR.Typed as T
import           Numeric (showHex)

-- | The C text that defines the function. Given the program's functions and
-- the name of an address of data.
assembly :: Isa -> Semantics -> Assembler -> S.Set Word64 -> (Word64 -> Piece) -> Image -> Word64 -> Either String [String]
assembly isa sem asm funcs dataName img entry = do
  when (end - start > 0x10000) (Left "its code is far apart")
  body <- go start
  Right (statement (map (\l -> (l, "")) (asPrologue asm start ++ concatMap (asOutside asm) others) ++ body ++ map (\l -> (l, "")) (asEnd asm)))
  where
    (insns, lifted) = instructionsOf isa sem funcs img entry
    byAddr = M.fromList [ (insnAddr i, i) | i <- insns ]
    constants = mapMaybe (asConstants asm) insns
    end = maximum (entry : map after insns ++ map snd constants)
    start = minimum (entry : map insnAddr insns ++ map fst constants)

    goals i = [ t | (_, ss) <- M.toAscList (between (insnAddr i) (after i)), s <- ss, t <- leads s ]
    between a b = M.takeWhileAntitone (< b) (M.dropWhileAntitone (< a) lifted)
    leads s = case s of
      T.Call (T.Const g) _ _ _ -> [fromInteger g]
      _ -> targetOf s
    wanted = S.fromList [ t | i <- insns, t <- goals i, t `M.member` byAddr ]
    others = S.toList (S.fromList [ f | i <- insns, t <- goals i, There f <- [target t] ])
    target t | t `M.member` byAddr = Here (label t)
             | otherwise           = There ("sub_" ++ showHex t "")
    label t = "L_" ++ showHex entry "" ++ "_" ++ showHex t ""

    go a
      | a >= end = Right []
      | Just i <- M.lookup a byAddr = do
          ps <- either (Left . (("0x" ++ showHex a ": ") ++)) Right
                  (asInsn asm [ (t, target t) | t <- goals i ] dataName i)
          ((here a ++) . ((ps, isaFormat isa i) :)) <$> go (after i)
      -- what is between (constants, tables, padding)
      | otherwise = case imgRead img a of
          Just w -> (([Text (asUnits asm [w])], "") :) <$> go (a + 1)
          Nothing -> Left "its code is not all in the image"
    here a = [ (l, "") | a == entry, l <- asEntry asm ("sub_" ++ showHex entry "") ]
             ++ [ ([Text (label a ++ ":")], "") | a `S.member` wanted ]

    statement ls = case asStyle asm of
      OneStatement -> [ "__asm__(" ] ++ [ "    " ++ literal ps "\\n" ++ note c | (ps, c) <- ls ] ++ [ ");" ]
      PerLine      -> [ "__asm(" ++ literal ps "" ++ ");" ++ note c | (ps, c) <- ls ]
    note c = if null c then "" else "  /* " ++ c ++ " */"

-- | Every instruction of a function that can run, in order, and what each
-- address was lifted to. (Of two that overlap the first: the parts of one
-- that is lifted in steps have addresses inside it.)
instructionsOf :: Isa -> Semantics -> S.Set Word64 -> Image -> Word64 -> ([Instruction], M.Map Word64 [T.Stmt])
instructionsOf isa sem funcs img entry = (whole 0 [ i | a <- M.keys lifted, live a, Right i <- [unitAt isa img a] ], lifted)
  where
    whole _ [] = []
    whole from (i : is) | insnAddr i < from = whole from is
                        | otherwise = i : whole (after i) is
    lifted = M.fromList [ (a, ss) | (a, _, ss) <- liftInsns isa (semLift sem) funcs img entry ]
    -- (not the cases of a jump table that its index cannot have)
    allBlocks = starts (functionBlocks isa (semRegs sem) (semLift sem) funcs img entry)
    kept = starts (functionCode isa sem funcs img entry)
    starts bs = S.fromList (map bStart bs)
    live a = maybe False (`S.member` kept) (S.lookupLE a allBlocks)

after :: Instruction -> Word64
after i = insnAddr i + fromIntegral (max 1 (insnUnits i))

-- | Whom a function calls in a way that C has no words for: an argument in
-- a register of its own choice, several results, or a register the caller
-- knows to be left alone (a compiler that sees both functions does all of
-- this). Given which parameters of a function are declared pointers. Between
-- two functions in C that is settled by what is printed for both; but if one
-- is assembly, the other must be too. With each, why.
joined :: Isa -> Semantics -> Assembler -> Program -> (Word64 -> String -> Bool) -> Image -> Word64 -> M.Map Word64 Joined
joined isa sem asm prog isPointer img entry = M.fromListWith (\new old -> case (old, new) of { (Kept _, Both _) -> new; _ -> old })
  [ (fromInteger g, why) | (T.Call (T.Const g) conv _ res, live) <- liveAfterCalls cfg code
                         , Just why <- [(Both <$> own (fromInteger g) conv [ n | T.Res r _ <- res, let n = T.regName r, M.member n (rmRegs rm) ]) `orElse` (Kept <$> kept g live)] ]
  where
    orElse a b = maybe b Just a
    rm = semRegs sem
    code = annotated isa sem prog img entry
    sigAt = sigOf prog
    own g conv res = case (conv, sigAt g) of
      _ | linked conv -> Just "it is called, and returns, by a register, not as C does"
      (_, Nothing) -> Nothing
      (_, Just s) | not (conventional asm rm (isPointer g) s) -> Just "it takes or gives values where C would not put them"
                  | not (returned rm (filter (given s) res)) -> Just "the caller reads results C would not give"
                  | otherwise -> Nothing
    -- a register the convention lets the callee change, which the caller
    -- reads after the call as it was before (a compiler that saw the callee
    -- knew it is left alone)
    -- (as it was: the callee may not write it, or write only a part of it)
    kept g live = case sigAt (fromInteger g) of
      Just s | n : _ <- [ n | n <- S.toList live, n `elem` rmCallerSave rm, n `notElem` modes, all (`notElem` concatMap (rmOverlaps rm) (sigRets s)) (rmOverlaps rm n) ] ->
        Just ("the caller keeps " ++ n ++ " across the call")
      _ -> Nothing
    modes = rmModes rm ++ map fst (rmModesAtCalls rm)
    -- what is read after the call comes from it, or from before it
    given s n = let in' rs = any (`elem` concatMap (rmOverlaps rm) rs) (rmOverlaps rm n) in in' (sigRets s) || not (in' (sigClobbers s))
    cfg = LiveCfg
      { lcRm = rm, lcSigs = [], lcAll = S.empty, lcUnit = 8
      -- (what its C returns: of a function nobody calls, a guess)
      , lcAtRet = const (S.fromList (maybe [] sigRets (sigAt entry)))
      , lcCallRd = const S.empty
      , lcResults = \_ live -> [ r | n <- nub (rmRetRegs rm ++ rmRareRets rm ++ rmCallerSave rm), n `S.member` live, Just r <- [M.lookup n (rmRegs rm)] ]
      }

-- | What a function calls by the link register: for each, the units of its
-- arguments on the stack, if a function called as C does can call it with
-- just what it was given: it takes and gives its values where C puts them
-- (on the stack without the return address, which it does not have there),
-- calls nothing itself, and changes only what C takes a call to change.
byLinkCalls :: Isa -> Semantics -> Assembler -> Program -> (Word64 -> String -> Bool) -> Image -> Word64 -> M.Map Word64 (Maybe Int)
byLinkCalls isa sem asm prog isPointer img entry = M.fromListWith (\a b -> min <$> a <*> b)
  [ (fromInteger g, units (fromInteger g))
  | b <- functionCode isa sem (pFuncs prog) img entry, T.Call (T.Const g) conv _ _ <- bStmts b, linked conv ]
  where
    rm = semRegs sem
    units g = case sigOf prog g of
      Just s | not (rmStackDown rm)
             , conventional asm rm (isPointer g) s { sigStack = [ (c - rmCallPush rm, n) | (c, n) <- sigStack s ] }
             , and [ lookup m (sigLeaves s) == Just v | (m, v) <- rmModesAtCalls rm, m `elem` sigClobbers s ]
             , all own (functionCode isa sem (pFuncs prog) img g) -> Just (fromInteger (maximum (0 : [ negate c | (c, _) <- sigStack s ])))
      _ -> Nothing
    own b = all fine (bStmts b)
    fine s = case s of
      T.Set r _ | n <- T.regName r -> M.notMember n (rmRegs rm) || rmVirtual rm n || n `elem` rmCallerSave rm || Just n == rmSP rm
      T.Store{} -> True
      T.Intrinsic{} -> False
      T.Call{} -> False
      T.Todo{} -> False
      _ -> True

-- | A function's code with what each call passes and gives.
annotated :: Isa -> Semantics -> Program -> Image -> Word64 -> [TBlock]
annotated isa sem prog img entry =
  annotateCalls (semRegs sem) (fmap sigParams . sigAt) (fmap sigClobbers . sigAt) (maybe [] sigLeaves . sigAt) (maybe [] sigRets . sigAt) (asUsual (pHelpers prog) (functionCode isa sem (pFuncs prog) img entry))
  where sigAt = sigOf prog

-- | Why two functions are printed in one form.
data Joined
  = Both String   -- ^ either way: what one does, the other's C cannot say
  | Kept String   -- ^ the caller keeps a register across the call: if it is
                  --   assembly, so is the callee (a caller in C keeps its
                  --   own variables, whatever the callee does)
  deriving (Eq, Show)

-- | Does a function take its arguments and give its results where a C
-- compiler puts them, by the calling convention? Given which parameters
-- are declared pointers.
conventional :: Assembler -> RegModel -> (String -> Bool) -> Sig -> Bool
conventional asm rm isPointer s =
  asPassed asm ([ Passed r (bits r) (isPointer r) (rmFloatReg rm r) Nothing | r <- sigParams s ] ++ [ Passed (slotName rm c) n False False (Just c) | Cell c n _ <- cellsOf rm (sigStack s) ])
  && null (sigLeft s) && returned rm (sigRets s)
  where bits r = maybe 0 someBits (M.lookup r (rmRegs rm))

-- | The first result register, an integer in two, or a float.
returned :: RegModel -> [String] -> Bool
returned rm rs = all (`elem` concatMap (rmOverlaps rm) (take 1 (rmRetRegs rm))) rs || isPair rm rs || (length rs == 1 && all (rmFloatReg rm) rs)

-- | A line as a C string. A name is an identifier of the C text too, so
-- that renaming it there renames it here.
literal :: [Piece] -> String -> String
literal ps end = unwords (map one (ps ++ [ Text end | not (null end) ]))
  where
    one (Text t) = "\"" ++ concatMap escaped t ++ "\""
    one (Name n) = "ASM_NAME(" ++ n ++ ")"
    escaped c = case c of { '"' -> "\\\""; '\t' -> "\\t"; _ -> [c] }
