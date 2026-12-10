module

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
Core and recursive SubCore procedures of Aziz and Mackenzie, together with their correctness proofs and
query counts.
-/
