/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Discrepancy.Verification

/-!
# Dividing a disputed strip and the residue between different groups

Every agent in each group values their group's cake at least n times as much as the other
group's cake. If each group divides its cake completely and without envy, even an agent who
gets their group's smallest acceptable share cannot envy an outsider.
-/

namespace EnvyFreeCake.Discrepancy

open Algolean.Algorithms MeasureTheory Set

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI} {A : Alloc (Fin n) UnitI}

private theorem group_average {cake : Set UnitI} (members : Finset (Fin n))
    (cover : cake = ⋃ j ∈ members, A.alloc j) (i : Fin n)
    (fair : ∀ j ∈ members, EFAgents ⟨A, a.valFuns⟩ i j) :
    ((a.valFuns i).val : Measure UnitI).real cake ≤
      n * ((a.valFuns i).val : Measure UnitI).real (A.alloc i) := by
  let μ : Measure UnitI := (a.valFuns i).val
  change μ.real cake ≤ n * μ.real (A.alloc i)
  rw [cover]
  calc
    _ ≤ ∑ j ∈ members, μ.real (A.alloc j) := measureReal_biUnion_finset_le ..
    _ ≤ ∑ _j ∈ members, μ.real (A.alloc i) := Finset.sum_le_sum fun j hj ↦
      Allocation.efAgents_iff_measureReal.mp (fair j hj)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      gcongr
      simpa using members.card_le_univ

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
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  by_cases hi : i ∈ members <;> by_cases hj : j ∈ members
  · exact fair i j (iff_of_true hi hj)
  · apply Allocation.efAgents_iff_measureReal.mpr
    apply le_of_mul_le_mul_left _ hn
    have sub : A.alloc j ⊆ rest := coverRest ▸ subset_iUnion₂_of_subset j
      (Finset.mem_compl.mpr hj) Subset.rfl
    exact (mul_le_mul_of_nonneg_left (measureReal_mono sub) hn.le).trans ((high i hi).trans
      (group_average members coverStrip i fun k hk ↦ fair i k (iff_of_true hi hk)))
  · apply Allocation.efAgents_iff_measureReal.mpr
    apply le_of_mul_le_mul_left _ hn
    have sub : A.alloc j ⊆ strip := coverStrip ▸ subset_iUnion₂_of_subset j hj Subset.rfl
    exact (mul_le_mul_of_nonneg_left (measureReal_mono sub) hn.le).trans ((low i hi).trans
      (group_average membersᶜ coverRest i fun k hk ↦ fair i k
        (iff_of_false hi (Finset.mem_compl.mp hk))))
  · exact fair i j (iff_of_false hi hj)

end EnvyFreeCake.Discrepancy
