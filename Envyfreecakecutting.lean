/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Loop.Verification
public import Envyfreecakecutting.ConnectedPieces.Loop.Complexity
public import Envyfreecakecutting.ConnectedPieces.Complexity
public import Envyfreecakecutting.ConnectedPieces.Verification
public import Envyfreecakecutting.Extraction.Partition
public import Envyfreecakecutting.Extraction.Complexity
public import Envyfreecakecutting.Discrepancy.Separation
public import Envyfreecakecutting.Discrepancy.Complexity
public import Envyfreecakecutting.Extraction.AttemptVerification
public import Envyfreecakecutting.GoLeft.Accumulation
public import Envyfreecakecutting.GoLeft.WorkingSet
public import Envyfreecakecutting.GoLeft.Selection
public import Envyfreecakecutting.GoLeft.Complexity
public import Envyfreecakecutting.GoLeft.Amplification
public import Envyfreecakecutting.Allocation.Domination
public import Envyfreecakecutting.Core.Sweep.Snapshots.Verification
public import Envyfreecakecutting.Core.Sweep.Bonus
public import Envyfreecakecutting.Core.Sweep.Complexity
public import Envyfreecakecutting.Core.Verification
public import Envyfreecakecutting.Core.Complexity
public import Envyfreecakecutting.CutAndChoose.Protocol
public import Envyfreecakecutting.Residue.Cache
public import Envyfreecakecutting.EqualPieces.Verification
public import Envyfreecakecutting.SubCore.TwoAgent.Verification
public import Envyfreecakecutting.SubCore.Recursive.Complexity
public import Envyfreecakecutting.SubCore.Recursive.Correctness
public import Envyfreecakecutting.SubCore.Recursive.Promotion

/-!
# Envy-free cake cutting

This library formalizes cake-cutting protocols in Algolean's Robertson–Webb query model. It
includes two-agent cut-and-choose, division into pieces of equal value for one agent, and the
Core and recursive SubCore procedures of Aziz and Mackenzie. A sweep gives each agent one turn
as cutter and returns an envy-free, proportional partial allocation with a bounded
    query cost. ConnectedPieces returns an envy-free partial
allocation in which each agent receives a connected interval worth at least one third of
their proportional share.
-/
