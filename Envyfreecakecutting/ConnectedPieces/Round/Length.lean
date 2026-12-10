/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Residue.Cache
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Using interval length for indifferent agents

SubCore compares values and issues marks even for agents other than the cutter. An agent whose
recorded whole-cake value is zero uses the uniform measure throughout the round. Its
interval values and cuts can then be calculated directly from the endpoints.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms MeasureTheory Residue

variable {α β : Type}

public noncomputable def lengthValuation : ValFunction UnitI :=
  ⟨⟨(volume : Measure ↥unitInterval),
    (inferInstance : IsFiniteMeasure (volume : Measure ↥unitInterval))⟩⟩

/-- The valuation profile that the round uses for comparisons. -/
public noncomputable def effectiveProfile (a : AllocInstance α UnitI)
    (totals : α → ℝ) : AllocInstance α UnitI :=
  { a with valFuns := fun i ↦ if totals i = 0 then lengthValuation else a.valFuns i }

public instance (a : AllocInstance α UnitI) (totals : α → ℝ)
    [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)] (i : α) :
    NullSingletonClass (((effectiveProfile a totals).valFuns i).val : Measure UnitI) := by
  by_cases hz : totals i = 0
  · simp only [effectiveProfile, hz, ite_true]
    exact (inferInstance : NullSingletonClass (volume : Measure ↥unitInterval))
  · simpa [effectiveProfile, hz] using
      (inferInstance : NullSingletonClass ((a.valFuns i).val : Measure UnitI))

/-- Convert an original cache row into the row used by the effective profile. -/
public noncomputable def effectiveCache (totals : α → ℝ) (cache : α → Component → ℝ)
    (i : α) (c : Component) : ℝ :=
  if totals i = 0 then (c.right : ℝ) - c.left else cache i c

public theorem cacheCorrect_effectiveCache (a : AllocInstance α UnitI) (totals : α → ℝ)
    (cache : α → Component → ℝ) {i : α} {ds} (hc : CacheCorrect (a.valFuns i) (cache i) ds) :
    CacheCorrect ((effectiveProfile a totals).valFuns i) (effectiveCache totals cache i) ds := by
  by_cases hz : totals i = 0
  · apply cacheCorrect_iff.mpr
    intro c _
    simp only [effectiveCache, effectiveProfile, hz, ite_true, intervalValue_eq]
    change _ = (volume : Measure ↥unitInterval).real _
    rw [Measure.real, unitInterval.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr c.le)]
  · apply cacheCorrect_iff.mpr
    simpa [effectiveProfile, effectiveCache, hz] using cacheCorrect_iff.mp hc

end EnvyFreeCake.ConnectedPieces
