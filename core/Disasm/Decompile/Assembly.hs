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
  , joined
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
  , Isa(isaDecode, isaFormat)
  , Piece(Name, Text)
  , Semantics
  , Target(Here, There)
  , semLift
  , semRegs
  )
import           Disasm.Decompile.CFG
  ( BlockOf(bStart, bStmts)
  , CfgStmt(targetOf)
  , functionBlocks
  , liftInsns
  )
import           Disasm.Decompile.Flow
  ( LiveCfg(LiveCfg, lcAll, lcAtRet, lcCallRd, lcResults, lcRm, lcUnit)
  , annotateCalls
  , dse
  )
import           Disasm.Decompile.Program
  ( Program(pFuncs)
  , Sig(sigClobbers, sigLeaves, sigLeft, sigParams, sigRets, sigStack)
  , sigOf
  )
import           Disasm.Decompile.Tables (functionCode)
import           Disasm.IR
  ( RegModel(rmCallerSave, rmFloatReg, rmRareRets, rmRegs, rmRetRegs)
  , isPair
  , rmOverlaps
  )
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
    -- every instruction that can run (the first of two that overlap: the
    -- parts of one that is lifted in steps have addresses inside it)
    insns = whole 0 [ i | a <- M.keys lifted, live a, Right i <- [isaDecode isa img a] ]
    whole _ [] = []
    whole from (i : is) | insnAddr i < from = whole from is
                        | otherwise = i : whole (after i) is
    after i = insnAddr i + fromIntegral (max 1 (insnUnits i))
    lifted = M.fromList [ (a, ss) | (a, _, ss) <- liftInsns isa (semLift sem) funcs img entry ]
    -- (not the cases of a jump table that its index cannot have)
    allBlocks = starts (functionBlocks isa (semLift sem) funcs img entry)
    kept = starts (functionCode isa sem funcs img entry)
    starts bs = S.fromList (map bStart bs)
    live a = maybe False (`S.member` kept) (S.lookupLE a allBlocks)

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

-- | Whom a function calls in a way that C has no words for: an argument in
-- a register of its own choice, several results, or a register the caller
-- knows to be left alone (a compiler that sees both functions does all of
-- this). Given which parameters of a function are declared pointers. Between two functions in C that is settled by what is printed for
-- both; but if one is assembly, the other must be too.
joined :: Isa -> Semantics -> Assembler -> Program -> (Word64 -> String -> Bool) -> Image -> Word64 -> S.Set Word64
joined isa sem asm prog isPointer img entry = S.fromList
  [ fromInteger g | b <- dse cfg code, T.Call (T.Const g) conv _ res <- bStmts b, own (fromInteger g) conv res ]
  where
    rm = semRegs sem
    code = annotateCalls rm (fmap sigParams . sigAt) (fmap sigClobbers . sigAt) (maybe [] sigLeaves . sigAt)
             (functionCode isa sem (pFuncs prog) img entry)
    sigAt = sigOf prog
    own g conv res = case (conv, sigAt g) of
      (T.Own _, _) -> True
      (_, Nothing) -> False
      (_, Just s)  -> not (asPassed asm [ (r, isPointer g r) | r <- sigParams s ] (not (null (sigStack s)))) || not (null (sigLeft s)) || not (returned (sigRets s))
                      || not (returned [ n | T.Res r _ <- res, let n = T.regName r, M.member n (rmRegs rm), given s n ])
    -- what is read after the call comes from it, or from before it
    given s n = let in' rs = any (`elem` concatMap (rmOverlaps rm) rs) (rmOverlaps rm n) in in' (sigRets s) || not (in' (sigClobbers s))
    -- the first result register, an integer in two, or a float
    returned rs = all (`elem` concatMap (rmOverlaps rm) (take 1 (rmRetRegs rm))) rs || isPair rm rs || (length rs == 1 && all (rmFloatReg rm) rs)
    cfg = LiveCfg
      { lcRm = rm, lcAll = S.empty, lcUnit = 8
      , lcAtRet = const (S.fromList (maybe [] sigRets (sigAt entry)))
      , lcCallRd = const S.empty
      , lcResults = \_ live -> [ r | n <- nub (rmRetRegs rm ++ rmRareRets rm ++ rmCallerSave rm), n `S.member` live, Just r <- [M.lookup n (rmRegs rm)] ]
      }

-- | A line as a C string. A name is an identifier of the C text too, so
-- that renaming it there renames it here.
literal :: [Piece] -> String -> String
literal ps end = unwords (map one (ps ++ [ Text end | not (null end) ]))
  where
    one (Text t) = "\"" ++ concatMap escaped t ++ "\""
    one (Name n) = "ASM_NAME(" ++ n ++ ")"
    escaped c = case c of { '"' -> "\\\""; '\t' -> "\\t"; _ -> [c] }
