/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Core.Verification

/-!
# Why at least one family lacks an extractor

The cutter values the original pieces equally. The sum of the cutter's bonuses over all
awards therefore equals the value of the residue. Some other agent's award has a bonus of
at least one nth of that value, even if the remaining cake is worth zero.
-/

namespace EnvyFreeCake.Core

open Algolean.Algorithms MeasureTheory Residue Set

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI} {cutter : Fin n} {cs : List Component}
variable {r : Result n} (h : IsAllocation a cutter cs r)

include h

public theorem IsAllocation.sum_cutter_bonus :
    ∑ i, r.bonus cutter i = ((a.valFuns cutter).val : Measure UnitI).real (carrier r.residue) := by
  let μ : Measure UnitI := (a.valFuns cutter).val
  have cakes := congrArg μ.real h.covers
  rw [measureReal_union (disjoint_iUnion_left.mpr h.disjointResidue) (measurableSet_carrier _),
    measureReal_iUnion_fintype h.disjoint r.allocation.allocMeasurable] at cakes
  have own : μ.real (r.allocation.alloc cutter) * n = μ.real (carrier cs) := by
    rw [h.cutterWhole, h.equalValue]
    exact div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt cutter.isLt)))
  simp only [h.bonus_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change n * μ.real (r.allocation.alloc cutter) - _ = _
  linarith

/-- At least one other agent's award has a large enough bonus to exclude the cutter from
its extractors at any later residue worth no more than the present one. -/
public theorem IsAllocation.exists_cutter_bonus (hn : 1 < n) :
    ∃ i ≠ cutter, ((a.valFuns cutter).val : Measure UnitI).real (carrier r.residue) ≤
      n * r.bonus cutter i := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj⟩ := exists_ne cutter
  let others := Finset.univ.erase cutter
  obtain ⟨i, hi, max⟩ := others.exists_max_image (r.bonus cutter)
    ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
  refine ⟨i, Finset.ne_of_mem_erase hi, ?_⟩
  rw [← h.sum_cutter_bonus]
  calc
    _ ≤ ∑ _k : Fin n, r.bonus cutter i := Finset.sum_le_sum fun k _ ↦ by
      by_cases hk : k = cutter
      · simpa [hk] using h.bonus_nonneg cutter i
      · exact max k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
    _ = _ := by simp

end EnvyFreeCake.Core
