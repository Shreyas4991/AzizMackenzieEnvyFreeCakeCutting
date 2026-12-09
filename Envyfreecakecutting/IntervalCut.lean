module

public import Envyfreecakecutting.Basic

/-!
# Cutting a prefix of one interval

`cutWithin` implements a cut on a bounded piece using Algolean's mark from a left endpoint.
A zero target returns the left endpoint. For a positive feasible target, clipping the reply
to the piece preserves its value even when the agent assigns zero value to some intervals.
-/

namespace EnvyFreeCake

open Algolean.Algorithms MeasureTheory Set

variable {α : Type}

/-- Cut a prefix of `[x,y]` of value `t` for `agent`. Correctness requires a feasible target. -/
public noncomputable def cutWithin (agent : α) (x y : UnitI) (t : ℝ) :
    Prog (RobertsonWebbQuery α) UnitI := do
  if t = 0 then return x
  let z ← RobertsonWebbQuery.mark agent x t
  return min z y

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
    (cutWithin agent x y t).eval (RobertsonWebbModel a) ∈ Icc x y := by
  by_cases ht : t = 0
  · simp [ht, hxy]
  · simp only [cutWithin, ite_eq_right ht, Prog.eval_bind, Prog.eval_pure, Prog.eval_lift]
    exact ⟨le_min (le_evalQuery_mark_of_ne_zero a agent x ht) hxy, min_le_right _ _⟩

grind_pattern eval_cutWithin_mem => (cutWithin agent x y t).eval (RobertsonWebbModel a)

/-- Rewrite a raw interval evaluation in terms of the valuation API. -/
@[simp, grind =]
public theorem evalQuery_eval (x y : UnitI) :
    (RobertsonWebbModel a).evalQuery (.eval agent x y) = intervalValue (a.valFuns agent) x y :=
  (intervalValue_eq _ x y).symm

@[simp]
public theorem time_cutWithin (x y : UnitI) (t : ℝ) :
    (cutWithin agent x y t).time (RobertsonWebbModel a) =
      if t = 0 then 0 else ⟨0, 1⟩ := by
  by_cases ht : t = 0 <;> simp [cutWithin, ht, RobertsonWebbModel]

/-- The raw mark interpreter attains any value for which an endpoint exists. -/
private theorem intervalValue_mark_of_exists {x : UnitI} {t : ℝ}
    (h : ∃ z, intervalValue (a.valFuns agent) x z = t) :
    intervalValue (a.valFuns agent) x ((RobertsonWebbModel a).evalQuery (.mark agent x t)) = t := by
  classical
  simp only [intervalValue_eq] at h ⊢
  simpa only [RobertsonWebbModel, dite_eq_left h] using h.choose_spec

/-- Clipping any exact mark preserves a feasible target, including on value plateaus. -/
private theorem intervalValue_clip_of_eq (v : ValFunction UnitI)
    {x y z : UnitI} {t : ℝ}
    (hz : intervalValue v x z = t) (hty : t ≤ intervalValue v x y) :
    intervalValue v x (min z y) = t := by
  rw [(monotone_intervalValue v x).map_min, hz, min_eq_left hty]

/-- A feasible bounded cut realizes the requested prefix value. -/
@[simp, grind =]
public theorem intervalValue_eval_cutWithin
    [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    {x y : UnitI} {t : ℝ} (hxy : x ≤ y) (ht : 0 ≤ t)
    (hty : t ≤ intervalValue (a.valFuns agent) x y) :
    intervalValue (a.valFuns agent) x ((cutWithin agent x y t).eval (RobertsonWebbModel a)) = t := by
  by_cases ht₀ : t = 0
  · simp [ht₀]
  obtain ⟨z, -, hz⟩ := exists_intervalValue_eq _ hxy ht hty
  simp only [cutWithin, ite_eq_right ht₀, Prog.eval_bind, Prog.eval_pure, Prog.eval_lift]
  exact intervalValue_clip_of_eq _ (intervalValue_mark_of_exists a agent ⟨z, hz⟩) hty

end EnvyFreeCake
