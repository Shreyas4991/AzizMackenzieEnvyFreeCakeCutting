/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Basic
public import Envyfreecakecutting.IntervalCut.Program
import all Envyfreecakecutting.IntervalCut.Program

/-!
# What a bounded interval cut returns

If the agent values individual points at zero, `cutWithin` attains any target between zero and
the value of the interval. The returned point lies in the interval, and the value remaining on
its right is the total minus the target. A zero target costs no queries, and any other target
costs one mark.
-/

namespace EnvyFreeCake

open Algolean.Algorithms MeasureTheory Set

variable {α : Type}

@[simp]
public theorem cutWithin_zero (agent : α) (x y : UnitI) :
    cutWithin agent x y 0 = pure x := by simp [cutWithin]

variable (a : AllocInstance α UnitI) (agent : α)

/-- A mark for a nonzero target cannot lie to the left of its starting point. -/
public theorem le_evalQuery_mark_of_ne_zero (x : UnitI) {t : ℝ} (ht : t ≠ 0) :
    x ≤ (RobertsonWebbModel a).evalQuery (.mark agent x t) := by
  classical
  simp only [RobertsonWebbModel]
  split
  next h =>
    by_contra! hz
    apply ht
    rw [← h.choose_spec]
    simpa only [intervalValue_eq] using intervalValue_of_lt (a.valFuns agent) hz
  next => exact x.property.2

/-- The cut returned by the Robertson–Webb model belongs to the specified piece. -/
public theorem eval_cutWithin_mem {x y : UnitI} (hxy : x ≤ y) (t : ℝ) :
    Value[a, cutWithin agent x y t] ∈ Icc x y := by
  by_cases ht : t = 0
  · simp [ht, hxy]
  · simp only [cutWithin, ite_eq_right ht, Prog.eval_bind, Prog.eval_pure, Prog.eval_lift]
    exact ⟨le_min (le_evalQuery_mark_of_ne_zero a agent x ht) hxy, min_le_right _ _⟩

grind_pattern eval_cutWithin_mem => Value[a, cutWithin agent x y t]

@[simp]
public theorem time_cutWithin (x y : UnitI) (t : ℝ) :
    Complexity[a, cutWithin agent x y t] =
      if t = 0 then 0 else ⟨0, 1⟩ := by
  by_cases ht : t = 0 <;> simp [cutWithin, ht, RobertsonWebbModel]

/-- The raw mark interpreter attains any value for which an endpoint exists. -/
private theorem intervalValue_mark_of_exists {x : UnitI} {t : ℝ}
    (h : ∃ z, intervalValue (a.valFuns agent) x z = t) :
    intervalValue (a.valFuns agent) x ((RobertsonWebbModel a).evalQuery (.mark agent x t)) = t := by
  classical
  simp only [intervalValue_eq] at h ⊢
  simpa only [RobertsonWebbModel, dite_eq_left h] using h.choose_spec

/-- A feasible bounded cut realizes the requested prefix value. -/
@[simp, grind =]
public theorem intervalValue_eval_cutWithin
    [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    {x y : UnitI} {t : ℝ} (hxy : x ≤ y) (ht : 0 ≤ t)
    (hty : t ≤ intervalValue (a.valFuns agent) x y) :
    intervalValue (a.valFuns agent) x Value[a, cutWithin agent x y t] = t := by
  by_cases ht₀ : t = 0
  · simp [ht₀]
  obtain ⟨z, -, hz⟩ := exists_intervalValue_eq _ hxy ht hty
  simp only [cutWithin, ite_eq_right ht₀, Prog.eval_bind, Prog.eval_pure, Prog.eval_lift]
  rw [(monotone_intervalValue _ x).map_min, intervalValue_mark_of_exists a agent ⟨z, hz⟩,
    min_eq_left hty]

/-- The suffix after a feasible cut has the complementary value, including on plateaus. -/
public theorem intervalValue_cutWithin_right
    [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    {x y : UnitI} {t : ℝ} (hxy : x ≤ y) (ht : 0 ≤ t) (hmax : t ≤
      intervalValue (a.valFuns agent) x y) :
    intervalValue (a.valFuns agent) Value[a, cutWithin agent x y t] y =
      intervalValue (a.valFuns agent) x y - t := by
  obtain ⟨hx, hy⟩ := eval_cutWithin_mem a agent hxy t
  linarith [intervalValue_add_intervalValue (a.valFuns agent) hx hy,
    intervalValue_eval_cutWithin a agent hxy ht hmax]

end EnvyFreeCake
