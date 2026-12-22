-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- Every module of the proofs (plan 0.16), so that formal/check.sh checks
-- them all from one root. A new module is added here.
module Everything where

import Anamorph.Word
import Anamorph.Word.Laws
import Anamorph.Word.Residue
import Anamorph.Word.Bits
import Anamorph.Word.BitLaws
import Anamorph.Word.Arith
import Anamorph.Word.Ring
import Anamorph.Word.Shift
import Anamorph.Prim
import Anamorph.IR.Expr
import Anamorph.IR.Typing
import Anamorph.IR.Eval
import Anamorph.IR.EvalI
import Anamorph.IR.EvalI.Model
import Anamorph.IR.Equal
import Anamorph.IR.Simplify
import Anamorph.IR.Simplify.Typing
import Anamorph.IR.Simplify.Value.Base
import Anamorph.IR.Simplify.Value.Bounds
import Anamorph.IR.Simplify.Value.Laws
import Anamorph.IR.Simplify.Value.Logic
import Anamorph.IR.Simplify.Value.BinSem
import Anamorph.IR.Simplify.Value.Bin
import Anamorph.IR.Simplify.Value.Shift
import Anamorph.IR.Simplify.Value.Width
import Anamorph.IR.Simplify.Value
import Anamorph.IR.Range
import Anamorph.Prim.Names
import Anamorph.IR.Stmt
import Anamorph.Flow.Live
import Anamorph.Flow.Prop
import Anamorph.Flow.Prop.Subst
import Anamorph.Flow.Prop.Rel
import Anamorph.Flow.Prop.Values
import Anamorph.Flow.Prop.Emit
import Anamorph.Flow.Prop.Copy
import Anamorph.Flow.Prop.Flags
import Anamorph.Flow.Prop.EqE
import Anamorph.Flow.Prop.Keep
import Anamorph.Flow.Prop.Assign
import Anamorph.Flow.Prop.Mem
import Anamorph.Flow.Prop.Stmts
import Anamorph.Flow.Prop.Block
import Anamorph.Flow.Prop.BlockSim
import Anamorph.Flow.Prop.Seeds
import Anamorph.Flow.Control
import Anamorph.Flow.Control.Sim
import Anamorph.Flow.Prop.GraphSim
import Anamorph.Flow.Prop.Splits
import Anamorph.Flow.Prop.Theorem
import Anamorph.Flow.Prop.Select
import Anamorph.Flow.Prop.Modes
import Anamorph.Word.Halves
import Anamorph.Prim.Names.NameMaps
import Anamorph.Prim.Names.Laws
import Anamorph.Flow.Sem
import Anamorph.Flow.Sem.Eval
import Anamorph.Flow.Live.Sets
import Anamorph.Flow.Live.Agree
import Anamorph.Flow.Live.Step
import Anamorph.Flow.Live.Back
import Anamorph.Prim.Names.Maps
import Anamorph.Flow.Sem.Graph
import Anamorph.Flow.Live.Dse
import Anamorph.Word.Slice
import Anamorph.IR.EvalI.Closed
import Anamorph.Flow.Live.PartOf
import Anamorph.Flow.Live.Parts
