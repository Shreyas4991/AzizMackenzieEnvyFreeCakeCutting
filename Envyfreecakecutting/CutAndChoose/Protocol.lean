/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.IntervalCut.Verification
public import Envyfreecakecutting.CutAndChoose.Program
import all Envyfreecakecutting.CutAndChoose.Program
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FinCases

/-!
# Why cut-and-choose is envy-free

The cutter values the two shares equally, and the chooser receives a share worth at least as
much to them as the other one. The shares are disjoint and cover the original interval. The
protocol asks three value queries and uses one mark exactly when the cutter gives the interval
positive value.
-/

namespace EnvyFreeCake

open Algolean.Algorithms MeasureTheory Set

namespace CutAndChoose

variable (a : AllocInstance (Fin 2) UnitI) {x z y : UnitI}

private theorem eval_choose (x z y : UnitI) (agent : Fin 2) :
    Value[a, choose x z y agent] =
      allocation x z y (if intervalValue (a.valFuns agent) z y ≤ intervalValue (a.valFuns agent) x z
        then agent else agent.rev) := by
  simp only [choose, Prog.eval_bind, Prog.eval_lift, Prog.eval_pure, evalQuery_eval]

/-- The chooser gets the closed left share whenever it is at least as valuable as the right. -/
public theorem alloc_chooser_choose (x z y : UnitI) (agent : Fin 2) :
    Value[a, choose x z y agent].alloc agent =
      if intervalValue (a.valFuns agent) z y ≤ intervalValue (a.valFuns agent) x z
      then Icc x z else Ioc z y := by
  rw [eval_choose]
  have hne : agent ≠ agent.rev := by decide +revert
  split <;> simp [allocation, hne]

/-- Specialization of the chooser's share to the default choice of agent 1. -/
public theorem alloc_one_choose (x z y : UnitI) :
    Value[a, choose x z y].alloc 1 =
      if intervalValue (a.valFuns 1) z y ≤ intervalValue (a.valFuns 1) x z
      then Icc x z else Ioc z y :=
  alloc_chooser_choose a x z y 1

private theorem disjoint_allocation (x z y : UnitI) (owner : Fin 2) :
    Pairwise (fun i j ↦ Disjoint ((allocation x z y owner).alloc i)
      ((allocation x z y owner).alloc j)) := by
  have hd : Disjoint (Icc x z) (Ioc z y) :=
    (Iic_disjoint_Ioc le_rfl).mono_left Icc_subset_Iic_self
  intro i j hij
  fin_cases owner <;> fin_cases i <;> fin_cases j <;> simp_all [allocation, hd.symm]

private theorem iUnion_allocation (hz : z ∈ Icc x y) (owner : Fin 2) :
    ⋃ i, (allocation x z y owner).alloc i = Icc x y := by
  ext p
  fin_cases owner <;> simpa [Fin.exists_fin_two, allocation, or_comm] using
    Set.ext_iff.mp (Icc_union_Ioc_eq_Icc hz.1 hz.2) p

/-- Every bisecting cut gives an envy-free choice, including when there are many legal marks. -/
public theorem ef_choose [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    {agent : Fin 2}
    (hcut : intervalValue (a.valFuns agent.rev) x z = intervalValue (a.valFuns agent.rev) z y) :
    EF ⟨Value[a, choose x z y agent], a.valFuns⟩ := by
  rw [eval_choose]
  intro i j
  change (a.valFuns i).val _ ≤ (a.valFuns i).val _
  rw [← NNReal.coe_le_coe]
  fin_cases agent <;> split <;> rename_i hchoice <;> fin_cases i <;> fin_cases j <;>
    first
    | solve | simp_all [allocation, coe_val_Ioc, ← intervalValue_eq]
    | simpa [allocation, coe_val_Ioc, ← intervalValue_eq] using le_of_not_ge hchoice

private noncomputable def cutPoint (x y : UnitI) (agent : Fin 2) : UnitI :=
  Value[a, cutWithin agent.rev x y (intervalValue (a.valFuns agent.rev) x y / 2)]

private theorem eval_cutAndChoose (x y : UnitI) (agent : Fin 2) :
    Value[a, cutAndChoose x y agent] =
      Value[a, choose x (cutPoint a x y agent) y agent] := by
  simp only [cutAndChoose, Prog.eval_bind, Prog.eval_lift, evalQuery_eval, cutPoint]

/-- The allocated shares are disjoint, including their endpoints. -/
public theorem pairwiseDisjoint_cutAndChoose (x y : UnitI) (agent : Fin 2 := 1) :
    Pairwise (fun i j ↦ Disjoint (Value[a, cutAndChoose x y agent].alloc i)
      (Value[a, cutAndChoose x y agent].alloc j)) := by
  rw [eval_cutAndChoose, eval_choose]
  exact disjoint_allocation _ _ _ _

/-- The two shares cover precisely the input interval. -/
@[simp]
public theorem iUnion_cutAndChoose (hxy : x ≤ y) (agent : Fin 2 := 1) :
    ⋃ i, Value[a, cutAndChoose x y agent].alloc i = Icc x y := by
  rw [eval_cutAndChoose, eval_choose]
  exact iUnion_allocation (eval_cutWithin_mem a agent.rev hxy _) _

/-- Cut-and-choose allocates the entire unit cake when called on its endpoints. -/
public theorem isComplete_cutAndChoose (agent : Fin 2 := 1) :
    Value[a, cutAndChoose (0 : unitInterval) (1 : unitInterval) agent].IsComplete := by
  intro p
  have hp : p ∈ Icc (0 : unitInterval) (1 : unitInterval) := ⟨p.property.1, p.property.2⟩
  rw [← iUnion_cutAndChoose a (show (0 : unitInterval) ≤ 1 from zero_le_one) agent] at hp
  exact mem_iUnion.mp hp

/-- Both agents weakly prefer their assigned share for finite valuations vanishing on points. -/
public theorem ef_cutAndChoose [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (hxy : x ≤ y) (agent : Fin 2 := 1) :
    EF ⟨Value[a, cutAndChoose x y agent], a.valFuns⟩ := by
  rw [eval_cutAndChoose]
  apply ef_choose
  have htotal := intervalValue_nonneg (a.valFuns agent.rev) x y
  rw [cutPoint, intervalValue_eval_cutWithin a _ hxy (by linarith) (by linarith),
    intervalValue_cutWithin_right a _ hxy (by linarith) (by linarith)]
  ring

/-- Three evaluations, and one mark precisely when the cutter assigns nonzero total value. -/
@[simp]
public theorem time_cutAndChoose (x y : UnitI) (agent : Fin 2 := 1) :
    Complexity[a, cutAndChoose x y agent] =
      ⟨3, if intervalValue (a.valFuns agent.rev) x y = 0 then 0 else 1⟩ := by
  simp only [cutAndChoose, choose, Prog.time_bind, Prog.time_lift, Prog.eval_lift, Prog.time_pure,
    evalQuery_eval, time_cutWithin, add_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]
  split <;> rfl

end CutAndChoose
end EnvyFreeCake
