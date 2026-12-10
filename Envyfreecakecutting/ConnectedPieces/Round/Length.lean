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
recorded whole-cake value is zero uses the uniform measure throughout the round. The reduction
answers that agent's queries internally from the known length measure.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms MeasureTheory Residue

variable {α β : Type}

public noncomputable def lengthValuation : ValFunction UnitI :=
  ⟨⟨(volume : Measure ↥unitInterval),
    (inferInstance : IsFiniteMeasure (volume : Measure ↥unitInterval))⟩⟩

private noncomputable def lengthInstance (α : Type) : AllocInstance α UnitI :=
  ⟨⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty⟩, fun _ ↦ lengthValuation⟩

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

private def queryAgent {β : Type} (q : RobertsonWebbQuery α β) : α :=
  match q with
  | .eval agent _ _ => agent
  | .mark agent _ _ => agent

/-- Route only positive-total agents' queries to the actual oracle. -/
public noncomputable def lengthReduction (totals : α → ℝ) : Reduction (RobertsonWebbQuery α)
    (RobertsonWebbQuery α) where
  reduce q := if totals (queryAgent q) =
    0 then pure ((RobertsonWebbModel (lengthInstance α)).evalQuery q) else q

private theorem eval_query_effective (a : AllocInstance α UnitI) (totals : α → ℝ)
    (q : RobertsonWebbQuery α β) :
    Value[a, (lengthReduction totals).reduce q] =
      (RobertsonWebbModel (effectiveProfile a totals)).evalQuery q := by
  have same {x y : AllocInstance α UnitI} (q : RobertsonWebbQuery α β)
      (h : x.valFuns (queryAgent q) = y.valFuns (queryAgent q)) :
      (RobertsonWebbModel x).evalQuery q = (RobertsonWebbModel y).evalQuery q := by
    cases q <;> dsimp only [queryAgent] at h <;> simp only [RobertsonWebbModel] <;> rw [h]
  by_cases hz : totals (queryAgent q) = 0
  · simp only [lengthReduction, hz, ite_true, Prog.eval_pure]
    apply same
    simp [effectiveProfile, lengthInstance, hz]
  · simp only [lengthReduction, hz, ite_false, Prog.eval_lift]
    apply same
    simp [effectiveProfile, hz]

public theorem eval_lengthReduction (a : AllocInstance α UnitI) (totals : α → ℝ)
    (p : Prog (RobertsonWebbQuery α) β) :
    Value[a, p.reduceProg (lengthReduction totals)] = Value[effectiveProfile a totals, p] :=
  Prog.reduceProg_eval _ _ _ _ (eval_query_effective a totals)

public theorem time_lengthReduction_le (a : AllocInstance α UnitI) (totals : α → ℝ)
    (p : Prog (RobertsonWebbQuery α) β) :
    Complexity[a, p.reduceProg (lengthReduction totals)] ≤
      Complexity[effectiveProfile a totals, p] := by
  induction p with
  | pure => exact le_rfl
  | liftBind q cont ih =>
    rw [Cslib.FreeM.liftBind_eq, Cslib.FreeM.bind_eq_bind]
    simp only [Prog.reduceProg, Cslib.FreeM.liftM_bind, Cslib.FreeM.liftM_lift, Prog.time_bind,
      Prog.eval_lift, Prog.time_lift, eval_query_effective]
    have tail := ih ((RobertsonWebbModel (effectiveProfile a totals)).evalQuery q)
    have step : Complexity[a, (lengthReduction totals).reduce q] ≤
        (RobertsonWebbModel (effectiveProfile a totals)).cost q := by
      cases q <;> simp only [lengthReduction] <;> split <;> simp [RobertsonWebbModel]
    exact ⟨Nat.add_le_add step.1 tail.1, Nat.add_le_add step.2 tail.2⟩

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
