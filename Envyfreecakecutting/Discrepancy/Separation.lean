/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Discrepancy.Group

/-!
# Dividing a disputed strip and the residue between different groups

Every agent in each group values their group's cake at least n times as much as the other
group's cake. If each group divides its cake completely and without envy, even an agent who
gets their group's smallest acceptable share cannot envy an outsider.
-/

namespace EnvyFreeCake.Discrepancy

open Algolean.Algorithms MeasureTheory Set

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI} {A : Alloc (Fin n) UnitI}

/-- Two complete envy-free subgroup divisions together give envy-freeness across groups. -/
public theorem ef_of_group_divisions (members : Finset (Fin n)) {strip rest : Set UnitI}
    (coverStrip : strip = ⋃ j ∈ members, A.alloc j)
    (coverRest : rest = ⋃ j ∈ membersᶜ, A.alloc j)
    (high : ∀ i ∈ members, let μ : Measure UnitI := (a.valFuns i).val
      n * μ.real rest ≤ μ.real strip)
    (low : ∀ i ∉ members, let μ : Measure UnitI := (a.valFuns i).val
      n * μ.real strip ≤ μ.real rest)
    (fair : ∀ i j, (i ∈ members ↔ j ∈ members) → EFAgents ⟨A, a.valFuns⟩ i j) :
    EF ⟨A, a.valFuns⟩ := by
  intro i j
  by_cases hi : i ∈ members <;> by_cases hj : j ∈ members
  · exact fair i j (iff_of_true hi hj)
  · exact Allocation.efAgents_of_group_preference coverStrip coverRest (Finset.mem_compl.mpr hj)
      (fun k hk ↦ fair i k (iff_of_true hi hk)) (high i hi)
  · exact Allocation.efAgents_of_group_preference coverRest coverStrip hj
      (fun k hk ↦ fair i k (iff_of_false hi (Finset.mem_compl.mp hk))) (low i hi)
  · exact fair i j (iff_of_false hi hj)

/-- The two groups produced by Discrepancy can divide their pieces independently.
Envy-freeness within each group then gives envy-freeness among all agents. -/
public theorem Separated.ef_of_group_divisions {members : Finset (Fin n)}
    {strip rest : Extraction.Piece n} (groups : Separated members strip rest)
    (hs : strip.Valid a) (hr : rest.Valid a)
    (coverStrip : Residue.carrier strip.components = ⋃ j ∈ members, A.alloc j)
    (coverRest : Residue.carrier rest.components = ⋃ j ∈ membersᶜ, A.alloc j)
    (fair : ∀ i j, (i ∈ members ↔ j ∈ members) → EFAgents ⟨A, a.valFuns⟩ i j)
    [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)] : EF ⟨A, a.valFuns⟩ := by
  apply Discrepancy.ef_of_group_divisions members coverStrip coverRest _ _ fair
  · exact fun i hi ↦ by simpa only [hr.value_eq, hs.value_eq] using groups.high i hi
  · exact fun i hi ↦ by simpa only [hr.value_eq, hs.value_eq] using (groups.low i hi).le

end EnvyFreeCake.Discrepancy
