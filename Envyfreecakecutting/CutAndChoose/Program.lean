module

public import Envyfreecakecutting.IntervalCut.Program

/-!
# Two-agent cut-and-choose

The cutter bisects the interval by value. The designated agent chooses the more valuable share,
taking the left share on a tie. The left share owns the cut point, even on a degenerate interval.
-/

namespace EnvyFreeCake

open Algolean.Algorithms Set

namespace CutAndChoose

private def allocation (x z y : UnitI) (leftOwner : Fin 2) : Alloc (Fin 2) UnitI where
  alloc i := if i = leftOwner then Icc x z else Ioc z y
  allocMeasurable i := by
    split
    · exact measurableSet_Icc
    · exact measurableSet_Ioc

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
