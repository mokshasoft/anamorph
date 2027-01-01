-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DeriveGeneric, StandaloneDeriving #-}
{-# OPTIONS_GHC -Wno-orphans #-}
-- | One function decompiled, up to where the notes come in: nearly all of
-- the work, and it depends on the image and its analysis only. So it can be
-- kept between runs (as bytes, 'packed') and used with any notes.
--
-- (The instances are here and not with their types: some of those are what
-- agda2hs writes, and no other module has a use for bytes.)
module Disasm.Decompile.Front
  ( Front(..)
  , packed
  , unpacked
  ) where

import qualified Anamorph.IR.Expr as FE
import           Data.Binary (Binary, decodeOrFail, encode)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as BL
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Decompile.CFG (Cases(Cases), Label(Default, Is))
import           Disasm.Decompile.Cond (Cond(After, Both, OneOf, Test))
import           Disasm.Decompile.Print
  ( PC
        ( PBreak, PContinue, PGoto, PIf, PIfBreak, PIfGoto, PLabel, PLoop, PRet, PRetCall, PStmt,
          PSwitch, PSwitchS )
  , PLoopKind(PDoWhile, PFor, PForever, PWhile)
  , TExpr(TExpr)
  , TStmt(TStmt)
  , Typed(TArgs, TNone, TStore, TVal)
  )
import           Disasm.IR
  ( BinOp
        ( Add, And, Eq, Fp, FpIs, Ge, Gt, LAnd, Le, LOr, Lt, Mul, Ne, Or, Sar16, Sar32, Sar64,
          SDiv, SDiv64, Shl, Shr, SMod, SMod64, SMulHi64, Sub, UDiv, UGe, UGt, ULe, ULt, UMod,
          UMulHi64, Xor )
  , Expr(Bin, Const, MemE, RegE, Sel, Un, Unk)
  , Reads(ReadsAny, ReadsRegs)
  , Stmt(Call, Comment, Goto, IfGoto, Intrinsic, Ret, Set, Store, Switch, Todo)
  , UnOp(Clz64, Ctz64, FpTo, Inv, Neg, Not, Popcnt, Sat32, SExt16, SExt32, SExt64, SExt8)
  )
import           Disasm.IR.Float
  ( FpFun
        ( F32Sqrt, F32ToF64, F64SatS16, F64SatS32, F64SatU16, F64SatU32, F64Sqrt, F64ToF32,
          F64ToS32, F64ToS64, S64ToF32, S64ToF64 )
  , FpOp(FAdd, FDiv, FMul, FSub)
  , FpRel(FEq, FLe, FLt)
  )
import           GHC.Generics (Generic)

data Front = Front
  { ftCode      :: [PC]                 -- ^ its code, structured
  , ftGotos     :: M.Map Word64 Int     -- ^ how many jumps go to each label
  , ftChecked   :: Bool                 -- ^ the structured form is checked to be the
                                        --   blocks' code (else these are the blocks)
  , ftPointers  :: S.Set String         -- ^ the variables found to be pointers
  , ftLocals    :: M.Map String Int     -- ^ stack slots that are variables, size in bits
  , ftSlots     :: S.Set Integer        -- ^ where they are, from the entry stack pointer
  , ftIncoming  :: [(Integer, Int)]     -- ^ stack arguments read from memory
  , ftNote      :: Maybe String         -- ^ why the frame was not (fully) analysed
  , ftSpRange   :: (Integer, Integer)   -- ^ the frame's extent
  , ftOnShared  :: Bool                 -- ^ its frame is on the shared stack, or it
                                        --   tells a callee where that one's starts
  , ftArgEscapes :: Bool                -- ^ an address of its stack arguments escapes
  , ftUnsaid    :: Maybe String         -- ^ what the C does not do
  , ftWidths    :: M.Map String Int     -- ^ the registers its code names, size in bits
  , ftLiveAtEntry :: S.Set String       -- ^ variables read before they are written
  , ftAccesses  :: S.Set (Integer, Int) -- ^ the fixed addresses it reads or writes, and
                                        --   how many bits
  } deriving Generic

packed :: Front -> BS.ByteString
packed = BL.toStrict . encode

-- | Nothing for bytes that are no function.
unpacked :: BS.ByteString -> Maybe Front
unpacked s = case decodeOrFail (BL.fromStrict s) of
  Right (rest, _, f) | BL.null rest -> Just f
  _ -> Nothing

instance Binary Front

deriving instance Generic PC
deriving instance Generic PLoopKind
deriving instance Generic TExpr
deriving instance Generic TStmt
deriving instance Generic Typed
deriving instance Generic (Cond s e)
deriving instance Generic Cases
deriving instance Generic Label
instance Binary PC
instance Binary PLoopKind
instance Binary TExpr
instance Binary TStmt
instance Binary Typed
instance (Binary s, Binary e) => Binary (Cond s e)
instance Binary Cases
instance Binary Label

deriving instance Generic Expr
deriving instance Generic Stmt
deriving instance Generic Reads
deriving instance Generic BinOp
deriving instance Generic UnOp
deriving instance Generic FpOp
deriving instance Generic FpRel
deriving instance Generic FpFun
instance Binary Expr
instance Binary Stmt
instance Binary Reads
instance Binary BinOp
instance Binary UnOp
instance Binary FpOp
instance Binary FpRel
instance Binary FpFun

deriving instance Generic FE.Expr
deriving instance Generic FE.W
deriving instance Generic FE.Reg
deriving instance Generic FE.BinOp
deriving instance Generic FE.ShOp
deriving instance Generic FE.RelOp
deriving instance Generic FE.LogOp
deriving instance Generic FE.UnOp
deriving instance Generic FE.FpOp
deriving instance Generic FE.FpRel
deriving instance Generic FE.FpFun
instance Binary FE.Expr
instance Binary FE.W
instance Binary FE.Reg
instance Binary FE.BinOp
instance Binary FE.ShOp
instance Binary FE.RelOp
instance Binary FE.LogOp
instance Binary FE.UnOp
instance Binary FE.FpOp
instance Binary FE.FpRel
instance Binary FE.FpFun
