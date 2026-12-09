module

public import Algolean.Models.RobertsonWebb

/-!
# Cutting a prefix of one interval

`cutWithin` implements a cut on a bounded piece using Algolean's mark from a left endpoint.
A zero target returns the left endpoint. For a positive feasible target, clipping the reply
to the piece preserves its value even when the agent assigns zero value to some intervals.
-/

namespace EnvyFreeCake

open Algolean.Algorithms

variable {α : Type}

/-- Cut a prefix of `[x,y]` of value `t` for `agent`. Correctness requires a feasible target. -/
public noncomputable def cutWithin (agent : α) (x y : UnitI) (t : ℝ) :
    Prog (RobertsonWebbQuery α) UnitI := do
  if t = 0 then return x
  let z ← RobertsonWebbQuery.mark agent x t
  return min z y

end EnvyFreeCake
