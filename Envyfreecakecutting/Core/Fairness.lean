/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Allocation

/-!
# Giving the cutter the last whole piece

The cutter values the original pieces equally, so every share taken from one of them is worth
at most the whole piece left for the cutter. Each other participant already prefers their own
share to that unused piece. These two comparisons extend envy-freeness to the cutter.
-/

namespace EnvyFreeCake.Core

open Algolean.Algorithms MeasureTheory

/-- Complete a partial allocation by giving the cutter an unused whole piece. -/
public theorem ef_of_whole {α ι : Type} (a : AllocInstance α UnitI) (agent : α)
    (allocation : Alloc α UnitI) (piece : ι → Set UnitI) (label : α → ι)
    (whole : allocation.alloc agent = piece (label agent))
    (equal : ∀ l, ((a.valFuns agent).val : Measure UnitI).real (piece l) =
      ((a.valFuns agent).val : Measure UnitI).real (piece (label agent)))
    (inside : ∀ i, allocation.alloc i ⊆ piece (label i))
    (fair : ∀ i ≠ agent, ∀ j ≠ agent,
      ((a.valFuns i).val : Measure UnitI).real (allocation.alloc j) ≤
      ((a.valFuns i).val : Measure UnitI).real (allocation.alloc i))
    (free : ∀ i ≠ agent, ((a.valFuns i).val : Measure UnitI).real (piece (label agent)) ≤
      ((a.valFuns i).val : Measure UnitI).real (allocation.alloc i)) :
    EF ⟨allocation, a.valFuns⟩ := by
  apply Allocation.ef_iff_measureReal.mpr
  intro i j
  by_cases hi : i = agent
  · subst i
    rw [whole]
    exact (measureReal_mono (inside j)).trans_eq (equal _)
  · by_cases hj : j = agent
    · simpa only [hj, whole] using free i hi
    · exact fair i hi j hj

end EnvyFreeCake.Core
