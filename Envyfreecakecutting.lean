module

public import Envyfreecakecutting.ConnectedPieces.Round.Verification
public import Envyfreecakecutting.ConnectedPieces.Round.Complexity
public import Envyfreecakecutting.ConnectedPieces.Complexity
public import Envyfreecakecutting.ConnectedPieces.Verification
public import Envyfreecakecutting.Core.Sweep.Verification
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
as cutter and returns an envy-free, proportional partial allocation with a bounded query cost. One ConnectedPieces round cuts candidates from
free gaps and updates the connected holdings and the cache for the next cutter.
-/
