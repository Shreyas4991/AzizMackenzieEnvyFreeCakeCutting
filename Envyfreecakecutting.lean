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
public import Envyfreecakecutting.Main.Verification
public import Envyfreecakecutting.Main.Complexity
public import Envyfreecakecutting.Extraction.Loop.Complexity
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

Main divides the unit interval into disjoint, envy-free shares for every positive number
of agents. It uses Algolean's Robertson–Webb queries. Recursive calls use the original
agents' names for queries and local indices for their awards. The library also includes
cut-and-choose and ConnectedPieces, which gives each agent a connected interval worth
at least one third of their proportional share.
-/
