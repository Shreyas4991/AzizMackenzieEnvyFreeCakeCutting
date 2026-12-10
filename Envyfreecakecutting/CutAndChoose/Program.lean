/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.IntervalCut.Program

/-!
# Two-agent cut-and-choose

One agent cuts an interval into two shares of equal value to that agent. The other agent chooses
the share they value more and takes the left share on a tie. The left share includes the cut
point, so each point goes to exactly one agent.
-/

namespace EnvyFreeCake

open Algolean.Algorithms Set

namespace CutAndChoose

private def allocation (x z y : UnitI) (leftOwner : Fin 2) : Alloc (Fin 2) UnitI where
  alloc i := if i = leftOwner then Icc x z else Ioc z y
  allocMeasurable i := by
    split <;> measurability

/-- At the given cut, `agent` compares the two shares. The cut point belongs to the left. -/
public noncomputable def choose (x z y : UnitI) (agent : Fin 2 := 1) :
    Prog (RobertsonWebbQuery (Fin 2)) (Alloc (Fin 2) UnitI) := do
  let left : ℝ ← RobertsonWebbQuery.eval agent x z
  let right : ℝ ← RobertsonWebbQuery.eval agent z y
  return allocation x z y (if right ≤ left then agent else agent.rev)

end CutAndChoose

/-- Cut-and-choose on `[x,y]` with `agent` choosing and the other agent cutting. -/
public noncomputable def cutAndChoose (x y : UnitI) (agent : Fin 2 := 1) :
    Prog (RobertsonWebbQuery (Fin 2)) (Alloc (Fin 2) UnitI) := do
  let cutter := agent.rev
  let total ← RobertsonWebbQuery.eval cutter x y
  let z ← cutWithin cutter x y (total / 2)
  CutAndChoose.choose x z y agent

end EnvyFreeCake
