/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Algolean.Models.RobertsonWebb

/-!
# Cutting a specified value from one interval

`cutWithin` takes an agent, an interval, and the value wanted from its left end. It returns the
left endpoint for a zero target. Otherwise it asks the agent for a mark and caps the answer at
the right endpoint, since a stretch of cake worth zero can extend past the interval.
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
