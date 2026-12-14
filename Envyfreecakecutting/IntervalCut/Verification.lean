/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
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

namespace Replay

variable {tape : List UnitI}

/-- A mark for a nonzero target cannot lie to the left of its starting point. -/
public theorem le_mark_of_ne_zero (x : UnitI) {t : ℝ} (ht : t ≠ 0) :
    x ≤ Replay.mark a tape agent x t := by
  rcases Replay.legal_mark a tape agent x t with h | ⟨_, h⟩
  · by_contra! hz
    exact ht (h.symm.trans (intervalValue_of_lt _ hz))
  · exact x.property.2.trans h.ge

/-- The cut returned by the Robertson–Webb model belongs to the specified piece. -/
public theorem eval_cutWithin_mem {x y : UnitI} (hxy : x ≤ y) (t : ℝ) :
    Value[a, tape, cutWithin agent x y t] ∈ Icc x y := by
  by_cases ht : t = 0
  · simp [ht, hxy]
  · simp only [cutWithin, ite_eq_right ht, Replay.eval_bind,
      Replay.eval_pure, Replay.eval_lift, Replay.answer]
    exact ⟨le_min (le_mark_of_ne_zero (tape := tape) a agent x ht) hxy, min_le_right _ _⟩

grind_pattern eval_cutWithin_mem => Value[a, tape, cutWithin agent x y t]

@[simp]
public theorem time_cutWithin (x y : UnitI) (t : ℝ) :
    Complexity[a, tape, cutWithin agent x y t] =
      if t = 0 then 0 else ⟨0, 1⟩ := by
  by_cases ht : t = 0 <;> simp [cutWithin, ht, RobertsonWebbModel]

/-- A feasible bounded cut realizes the requested prefix value. -/
@[simp, grind =]
public theorem intervalValue_eval_cutWithin
    [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    {x y : UnitI} {t : ℝ} (hxy : x ≤ y) (ht : 0 ≤ t)
    (hty : t ≤ intervalValue (a.valFuns agent) x y) :
    intervalValue (a.valFuns agent) x Value[a, tape, cutWithin agent x y t] = t := by
  by_cases ht₀ : t = 0
  · simp [ht₀]
  obtain ⟨z, -, hz⟩ := exists_intervalValue_eq _ hxy ht hty
  simp only [cutWithin, ite_eq_right ht₀, Replay.eval_bind, Replay.eval_pure,
    Replay.eval_lift, Replay.answer]
  have hv := (Replay.legal_mark a tape agent x t).resolve_right (fun h ↦ h.1 ⟨z, hz⟩)
  rw [(monotone_intervalValue _ x).map_min, hv, min_eq_left hty]

/-- The suffix after a feasible cut has the complementary value, including on plateaus. -/
public theorem intervalValue_cutWithin_right
    [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    {x y : UnitI} {t : ℝ} (hxy : x ≤ y) (ht : 0 ≤ t) (hmax : t ≤
      intervalValue (a.valFuns agent) x y) :
    intervalValue (a.valFuns agent) Value[a, tape, cutWithin agent x y t] y =
      intervalValue (a.valFuns agent) x y - t := by
  obtain ⟨hx, hy⟩ := eval_cutWithin_mem (tape := tape) a agent hxy t
  linarith [intervalValue_add_intervalValue (a.valFuns agent) hx hy,
    intervalValue_eval_cutWithin (tape := tape) a agent hxy ht hmax]

end Replay

/-- A nonzero mark cannot precede the starting point, even when the target is infeasible. -/
public theorem le_evalQuery_mark_of_ne_zero (x : UnitI) {t : ℝ} (ht : t ≠ 0) :
    x ≤ (RobertsonWebbModel a).evalQuery (.mark agent x t) :=
  by exact Replay.le_mark_of_ne_zero (tape := []) a agent x ht

/-- The returned prefix ends within the interval. -/
public theorem eval_cutWithin_mem {x y : UnitI} (hxy : x ≤ y) (t : ℝ) :
    Value[a, cutWithin agent x y t] ∈ Icc x y := by
  simpa only [Replay.eval_nil] using
    Replay.eval_cutWithin_mem (tape := []) a agent hxy t

grind_pattern eval_cutWithin_mem => Value[a, cutWithin agent x y t]

@[simp]
public theorem time_cutWithin (x y : UnitI) (t : ℝ) :
    Complexity[a, cutWithin agent x y t] =
      if t = 0 then 0 else ⟨0, 1⟩ := by
  simpa only [Replay.time_nil] using
    Replay.time_cutWithin (tape := []) a agent x y t

@[simp, grind =]
public theorem intervalValue_eval_cutWithin
    [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    {x y : UnitI} {t : ℝ} (hxy : x ≤ y) (ht : 0 ≤ t)
    (hty : t ≤ intervalValue (a.valFuns agent) x y) :
    intervalValue (a.valFuns agent) x Value[a, cutWithin agent x y t] = t := by
  simpa only [Replay.eval_nil] using
    Replay.intervalValue_eval_cutWithin (tape := []) a agent hxy ht hty

public theorem intervalValue_cutWithin_right
    [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    {x y : UnitI} {t : ℝ} (hxy : x ≤ y) (ht : 0 ≤ t) (hmax : t ≤
      intervalValue (a.valFuns agent) x y) :
    intervalValue (a.valFuns agent) Value[a, cutWithin agent x y t] y =
      intervalValue (a.valFuns agent) x y - t := by
  simpa only [Replay.eval_nil] using
    Replay.intervalValue_cutWithin_right (tape := []) a agent hxy ht hmax

end EnvyFreeCake
