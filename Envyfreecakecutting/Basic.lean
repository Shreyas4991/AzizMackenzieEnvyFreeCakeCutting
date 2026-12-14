/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Algolean.Models.RobertsonWebb
import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.UnitInterval

/-!
# Finding a cut of a given value

A Robertson–Webb mark asks an agent where to end an interval so that it has a specified value.
If individual points have value zero, the value from a fixed left endpoint varies continuously
with the right endpoint. Thus every value between zero and the value of the whole interval
occurs at some cut.
-/

namespace EnvyFreeCake

open Algolean.Algorithms MeasureTheory Set Filter
open scoped Topology

/-- The result of running a Robertson–Webb program on allocation instance `a`. -/
scoped notation "Value[" a ", " p "]" => Prog.eval p (RobertsonWebbModel a)

/-- The numbers of evaluation and mark queries made by the program on instance `a`. -/
scoped notation "Complexity[" a ", " p "]" => Prog.time p (RobertsonWebbModel a)

/-- The real-valued answer to an interval evaluation. -/
public noncomputable def intervalValue (v : ValFunction UnitI) (x y : UnitI) : ℝ :=
  v.val (Icc x y)

variable (v : ValFunction UnitI) {x y z : UnitI}

/-- Express a prefix value in terms of the agent's finite measure. -/
public theorem intervalValue_eq (x y : UnitI) : intervalValue v x y = v.val (Icc x y) := by rfl

/-- Express the Robertson–Webb evaluation query in terms of interval value. -/
public theorem evalQuery_eval {α : Type} (a : AllocInstance α UnitI) (agent : α) (x y : UnitI) :
    (RobertsonWebbModel a).evalQuery (.eval agent x y) = intervalValue (a.valFuns agent) x y :=
  (intervalValue_eq _ x y).symm

@[simp, grind =]
public theorem intervalValue_of_lt (h : y < x) : intervalValue v x y = 0 := by
  simp [intervalValue, Icc_eq_empty_of_lt h, FiniteMeasure.coeFn_def]

@[simp] public theorem intervalValue_nonneg (x y : UnitI) : 0 ≤ intervalValue v x y :=
  NNReal.coe_nonneg _

grind_pattern intervalValue_nonneg => intervalValue v x y

public theorem monotone_intervalValue (x : UnitI) : Monotone (intervalValue v x) :=
  fun _ _ h ↦ NNReal.coe_le_coe.mpr (v.val.apply_mono (Icc_subset_Icc_right h))

variable [NullSingletonClass (v.val : Measure UnitI)]

@[simp, grind =]
public theorem intervalValue_self (x : UnitI) : intervalValue v x x = 0 := by
  simp [intervalValue, FiniteMeasure.coeFn_def]

/-- Opening the left endpoint preserves interval value for atomless valuations. -/
public theorem coe_val_Ioc (x y : UnitI) : (v.val (Ioc x y) : ℝ) = intervalValue v x y := by
  change (v.val : Measure UnitI).real (Ioc x y) = _
  rw [measureReal_congr Ioc_ae_eq_Icc, intervalValue_eq, FiniteMeasure.measureReal_eq_coe_coeFn]

/-- Adjacent closed intervals count their shared endpoint only at value zero. -/
@[simp]
public theorem intervalValue_add_intervalValue (hxy : x ≤ y) (hyz : y ≤ z) :
    intervalValue v x y + intervalValue v y z = intervalValue v x z := by
  let μ : Measure UnitI := v.val
  change μ.real (Icc x y) + μ.real (Icc y z) = μ.real (Icc x z)
  have hd : Disjoint (Icc x y) (Ioc y z) :=
    (Iic_disjoint_Ioc le_rfl).mono_left Icc_subset_Iic_self
  rw [← Icc_union_Ioc_eq_Icc hxy hyz, measureReal_union hd measurableSet_Ioc,
    measureReal_congr Ioc_ae_eq_Icc]

private theorem continuous_intervalValue (x : UnitI) : Continuous (intervalValue v x) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply (ENNReal.tendsto_toReal (measure_ne_top (v.val : Measure UnitI) _)).comp
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 y) measurableSet_Icc
    (fun z : UnitI ↦ measurableSet_Icc (a := x) (b := z))
  filter_upwards [(v.val : Measure UnitI).ae_ne y] with p hp
  rcases hp.lt_or_gt with h | h
  · filter_upwards [lt_mem_nhds (α := ↥unitInterval) h] with z hz
    change p < z at hz
    simp [mem_Icc, h.le, hz.le]
  · filter_upwards [gt_mem_nhds (α := ↥unitInterval) h] with z hz
    change z < p at hz
    simp [mem_Icc, h.not_ge, hz.not_ge]

/-- Every feasible target is attained inside the specified interval. -/
public theorem exists_intervalValue_eq (hxy : x ≤ y) {t : ℝ} (ht : 0 ≤ t)
    (hty : t ≤ intervalValue v x y) : ∃ z ∈ Icc x y, intervalValue v x z = t :=
  intermediate_value_Icc (α := ↥unitInterval) hxy (continuous_intervalValue v x).continuousOn
    ⟨by simpa using ht, hty⟩

end EnvyFreeCake
