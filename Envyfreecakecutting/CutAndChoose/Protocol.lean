module

public import Envyfreecakecutting.IntervalCut
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FinCases

/-!
# Two-agent cut-and-choose

The cutter bisects the interval by value. The designated agent chooses the more valuable share,
taking the left share on a tie. The left share owns the cut point, even on a degenerate interval.
-/

namespace EnvyFreeCake

open Algolean.Algorithms MeasureTheory Set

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

variable (a : AllocInstance (Fin 2) UnitI) {x z y : UnitI}

private theorem eval_choose (x z y : UnitI) (agent : Fin 2) :
    (choose x z y agent).eval (RobertsonWebbModel a) =
      allocation x z y (if intervalValue (a.valFuns agent) z y ≤ intervalValue (a.valFuns agent) x z
        then agent else agent.rev) := by
  simp only [choose, Prog.eval_bind, Prog.eval_lift, Prog.eval_pure, evalQuery_eval]

/-- The chooser gets the closed left share whenever it is at least as valuable as the right. -/
public theorem alloc_chooser_choose (x z y : UnitI) (agent : Fin 2) :
    ((choose x z y agent).eval (RobertsonWebbModel a)).alloc agent =
      if intervalValue (a.valFuns agent) z y ≤ intervalValue (a.valFuns agent) x z
      then Icc x z else Ioc z y := by
  rw [eval_choose]
  have hne : agent ≠ agent.rev := by fin_cases agent <;> decide
  split <;> simp [allocation, hne]

/-- Specialization of the chooser's share to the default choice of agent 1. -/
public theorem alloc_one_choose (x z y : UnitI) :
    ((choose x z y).eval (RobertsonWebbModel a)).alloc 1 =
      if intervalValue (a.valFuns 1) z y ≤ intervalValue (a.valFuns 1) x z
      then Icc x z else Ioc z y :=
  alloc_chooser_choose a x z y 1

private theorem disjoint_allocation (x z y : UnitI) (owner : Fin 2) :
    Pairwise (fun i j ↦ Disjoint ((allocation x z y owner).alloc i)
      ((allocation x z y owner).alloc j)) := by
  have hd : Disjoint (Icc x z) (Ioc z y) :=
    Set.disjoint_left.mpr fun _ hl hr ↦ hr.1.not_ge hl.2
  intro i j hij
  fin_cases owner <;> fin_cases i <;> fin_cases j <;> simp_all [allocation, hd.symm]

private theorem iUnion_allocation (hz : z ∈ Icc x y) (owner : Fin 2) :
    ⋃ i, (allocation x z y owner).alloc i = Icc x y := by
  have hunion (f : Fin 2 → Set UnitI) : ⋃ i, f i = f 0 ∪ f 1 := by
    ext p
    simp [Fin.exists_fin_two]
  rw [hunion]
  fin_cases owner <;> simpa [allocation, union_comm] using Icc_union_Ioc_eq_Icc hz.1 hz.2

private theorem coe_value_Ioc (v : ValFunction UnitI) [NullSingletonClass (v.val : Measure UnitI)]
    (z y : UnitI) : (v.val (Ioc z y) : ℝ) = intervalValue v z y := by
  change (v.val : Measure UnitI).real (Ioc z y) = _
  rw [measureReal_congr Ioc_ae_eq_Icc, intervalValue_eq, FiniteMeasure.measureReal_eq_coe_coeFn]

/-- Every bisecting cut gives an envy-free choice, including when there are many legal marks. -/
public theorem ef_choose [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    {agent : Fin 2}
    (hcut : intervalValue (a.valFuns agent.rev) x z = intervalValue (a.valFuns agent.rev) z y) :
    EF ⟨(choose x z y agent).eval (RobertsonWebbModel a), a.valFuns⟩ := by
  rw [eval_choose]
  intro i j
  change (a.valFuns i).val _ ≤ (a.valFuns i).val _
  rw [← NNReal.coe_le_coe]
  fin_cases agent <;> split <;> rename_i hchoice <;> fin_cases i <;> fin_cases j <;>
    simp_all [allocation, coe_value_Ioc, ← intervalValue_eq]
  all_goals exact hchoice.le

end CutAndChoose

/-- Cut-and-choose on `[x,y]` with `agent` choosing and the other agent cutting. -/
public noncomputable def cutAndChoose (x y : UnitI) (agent : Fin 2 := 1) :
    Prog (RobertsonWebbQuery (Fin 2)) (Alloc (Fin 2) UnitI) := do
  let cutter := agent.rev
  let total ← RobertsonWebbQuery.eval cutter x y
  let z ← cutWithin cutter x y (total / 2)
  CutAndChoose.choose x z y agent

namespace CutAndChoose

variable (a : AllocInstance (Fin 2) UnitI) {x y : UnitI}

private noncomputable def cutPoint (x y : UnitI) (agent : Fin 2) : UnitI :=
  (cutWithin agent.rev x y (intervalValue (a.valFuns agent.rev) x y / 2)).eval
    (RobertsonWebbModel a)

private theorem eval_cutAndChoose (x y : UnitI) (agent : Fin 2) :
    (cutAndChoose x y agent).eval (RobertsonWebbModel a) =
      (choose x (cutPoint a x y agent) y agent).eval (RobertsonWebbModel a) := by
  simp only [cutAndChoose, Prog.eval_bind, Prog.eval_lift, evalQuery_eval, cutPoint]

/-- The allocated shares are disjoint, including their endpoints. -/
public theorem pairwiseDisjoint_cutAndChoose (x y : UnitI) (agent : Fin 2 := 1) :
    Pairwise (fun i j ↦ Disjoint (((cutAndChoose x y agent).eval (RobertsonWebbModel a)).alloc i)
      (((cutAndChoose x y agent).eval (RobertsonWebbModel a)).alloc j)) := by
  rw [eval_cutAndChoose, eval_choose]
  exact disjoint_allocation _ _ _ _

/-- The two shares cover precisely the input interval. -/
@[simp]
public theorem iUnion_cutAndChoose (hxy : x ≤ y) (agent : Fin 2 := 1) :
    ⋃ i, ((cutAndChoose x y agent).eval (RobertsonWebbModel a)).alloc i = Icc x y := by
  rw [eval_cutAndChoose, eval_choose]
  exact iUnion_allocation (eval_cutWithin_mem a agent.rev hxy _) _

/-- Cut-and-choose allocates the entire unit cake when called on its endpoints. -/
public theorem isComplete_cutAndChoose (agent : Fin 2 := 1) :
    ((cutAndChoose (0 : unitInterval) (1 : unitInterval) agent).eval
      (RobertsonWebbModel a)).IsComplete := by
  intro p
  have hp : p ∈ Icc (0 : unitInterval) (1 : unitInterval) := ⟨p.property.1, p.property.2⟩
  rw [← iUnion_cutAndChoose a (show (0 : unitInterval) ≤ 1 from zero_le_one) agent] at hp
  exact mem_iUnion.mp hp

/-- Both agents weakly prefer their assigned share for finite valuations vanishing on points. -/
public theorem ef_cutAndChoose [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (hxy : x ≤ y) (agent : Fin 2 := 1) :
    EF ⟨(cutAndChoose x y agent).eval (RobertsonWebbModel a), a.valFuns⟩ := by
  rw [eval_cutAndChoose]
  apply ef_choose
  have htotal := intervalValue_nonneg (a.valFuns agent.rev) x y
  have hz : cutPoint a x y agent ∈ Icc x y := eval_cutWithin_mem a agent.rev hxy _
  have hhalf : intervalValue (a.valFuns agent.rev) x (cutPoint a x y agent) =
      intervalValue (a.valFuns agent.rev) x y / 2 :=
    intervalValue_eval_cutWithin a agent.rev hxy (by linarith) (by linarith)
  have hadd := intervalValue_add_intervalValue (a.valFuns agent.rev) hz.1 hz.2
  linarith

/-- Three evaluations, and one mark precisely when the cutter assigns nonzero total value. -/
@[simp]
public theorem time_cutAndChoose (x y : UnitI) (agent : Fin 2 := 1) :
    (cutAndChoose x y agent).time (RobertsonWebbModel a) =
      ⟨3, if intervalValue (a.valFuns agent.rev) x y = 0 then 0 else 1⟩ := by
  simp only [cutAndChoose, choose, Prog.time_bind, Prog.time_lift, Prog.eval_lift, Prog.time_pure,
    evalQuery_eval, time_cutWithin, add_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]
  split <;> rfl

end CutAndChoose
end EnvyFreeCake
