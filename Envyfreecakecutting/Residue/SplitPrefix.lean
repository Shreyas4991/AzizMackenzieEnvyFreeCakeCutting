/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Residue.Program
import all Envyfreecakecutting.Residue.Program
public import Envyfreecakecutting.IntervalCut.Verification
import Mathlib.Order.Interval.Set.ProjIcc

/-!
# The value and cost of a cut across several intervals

To take a specified value from the left of the remaining cake, `splitPrefix` first counts whole
intervals using the agent's stored values. For an attainable target, the portion taken has
exactly that value. A mark is needed only when the target falls strictly inside one interval's
value.
-/

namespace EnvyFreeCake.Residue

open Algolean.Algorithms MeasureTheory Set

variable {tape : List UnitI}

variable {α : Type}

@[simp] public theorem splitPrefix_zero (agent : α) (cache : Component → ℝ) (cs : List Component) :
    splitPrefix agent cache cs 0 = pure .start := by
  cases cs <;> simp [splitPrefix]

/-- All cached component values agree with the agent's interval evaluations. -/
public def CacheCorrect (v : ValFunction UnitI) (cache : Component → ℝ)
    (cs : List Component) : Prop :=
  ∀ c ∈ cs, cache c = intervalValue v c.left c.right

public theorem cacheCorrect_iff {v cache cs} : CacheCorrect v cache cs ↔
    ∀ c ∈ cs, cache c = intervalValue v c.left c.right := by rfl

@[simp] public theorem cacheCorrect_nil {v cache} : CacheCorrect v cache
    [] := by simp [CacheCorrect]

@[simp] public theorem cacheCorrect_append {v cache xs ys} :
    CacheCorrect v cache (xs ++ ys) ↔ CacheCorrect v cache xs ∧ CacheCorrect v cache ys := by
  simp [CacheCorrect, or_imp, forall_and]

@[simp] public theorem cacheCorrect_cons {v cache c cs} :
    CacheCorrect v cache (c :: cs) ↔
      cache c = intervalValue v c.left c.right ∧ CacheCorrect v cache cs := by
  simp [CacheCorrect]

/-- Summing a valid cache evaluates a disconnected residue without further queries. -/
public theorem sum_cache_eq_measureReal (v : ValFunction UnitI)
    [NullSingletonClass (v.val : Measure UnitI)] {cache cs}
    (hs : Ordered cs) (hc : CacheCorrect v cache cs) :
    (cs.map cache).sum = (v.val : Measure UnitI).real (carrier cs) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨hb, ht⟩ := ordered_cons.mp hs
    obtain ⟨hv, hc⟩ := cacheCorrect_cons.mp hc
    rw [List.map_cons, List.sum_cons, carrier_cons, measureReal_union hb.disjoint
      (measurableSet_carrier cs), c.measureReal_carrier v, hv, ih ht hc]

variable (a : AllocInstance α UnitI) (agent : α) (cache : Component → ℝ)

/-- The prefix has the requested value for every target between zero and the residue's value. -/
public theorem measureReal_prefix_splitPrefix
    [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    {cs : List Component} (hs : Ordered cs) (hc : CacheCorrect (a.valFuns agent) cache cs)
    {target : ℝ} (ht : 0 ≤ target)
    (hmax : target ≤ ((a.valFuns agent).val : Measure UnitI).real (carrier cs)) :
    ((a.valFuns agent).val : Measure UnitI).real
      (carrier Value[a, tape, splitPrefix agent cache cs target].prefix) =
      target := by
  let v := a.valFuns agent
  let μ : Measure UnitI := v.val
  change target ≤ μ.real (carrier cs) at hmax
  change μ.real _ = target
  induction cs generalizing target with
  | nil =>
    have : target = 0 := le_antisymm (by simpa using hmax) ht
    simp [splitPrefix, this]
  | cons c cs ih =>
    obtain ⟨hb, hs⟩ := ordered_cons.mp hs
    obtain ⟨hval, hc⟩ := cacheCorrect_cons.mp hc
    have hmass : μ.real c.carrier = cache c := (c.measureReal_carrier v).trans hval.symm
    rw [carrier_cons, measureReal_union hb.disjoint (measurableSet_carrier cs), hmass] at hmax
    by_cases hzero : target ≤ 0
    · simp [splitPrefix, le_antisymm hzero ht]
    by_cases hlt : target < cache c
    · let z := Value[a, tape, cutWithin agent c.left c.right target]
      simp only [splitPrefix, ite_eq_right hzero, ite_eq_left hlt,
        Replay.eval_bind, Replay.eval_pure,
        PrefixCut.prefix_split, carrier_cons, carrier_nil, union_empty,
        Function.Embedding.refl_apply]
      rw [Component.measureReal_carrier _ v, Component.take_left, Component.take_right,
        projIcc_of_mem c.le (Replay.eval_cutWithin_mem (tape := tape) a agent c.le target)]
      exact Replay.intervalValue_eval_cutWithin (tape := tape) a agent c.le ht (hval ▸ hlt.le)
    by_cases heq : target = cache c
    · simp only [splitPrefix, ite_eq_right hzero, ite_eq_right hlt, ite_eq_left heq,
        Replay.eval_pure,
        PrefixCut.prefix_skip, PrefixCut.prefix_start, carrier_cons, carrier_nil, union_empty]
      exact hmass.trans heq.symm
    let k := Value[a, tape, splitPrefix agent cache cs (target - cache c)]
    have htail : μ.real (carrier k.prefix) = target - cache c :=
      ih hs hc (by linarith) (by linarith)
    simp only [splitPrefix, ite_eq_right hzero, ite_eq_right hlt, ite_eq_right heq,
      Replay.eval_bind, Replay.eval_pure, PrefixCut.prefix_skip, carrier_cons]
    rw [measureReal_union (hb.disjoint.mono_right k.carrier_prefix_subset)
      (measurableSet_carrier _),
      hmass, htail]
    ring

/-- The suffix retains exactly the original value less the value assigned to the prefix. -/
public theorem measureReal_suffix_splitPrefix
    [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    {cs : List Component} (hs : Ordered cs) (hc : CacheCorrect (a.valFuns agent) cache cs)
    {target : ℝ} (ht : 0 ≤ target)
    (hmax : target ≤ ((a.valFuns agent).val : Measure UnitI).real (carrier cs)) :
    ((a.valFuns agent).val : Measure UnitI).real
      (carrier Value[a, tape, splitPrefix agent cache cs target].suffix) =
      ((a.valFuns agent).val : Measure UnitI).real (carrier cs) - target := by
  have hadd := (Value[a, tape, splitPrefix agent cache cs target]).measureReal_prefix_add_suffix hs
    ((a.valFuns agent).val : Measure UnitI)
  rw [measureReal_prefix_splitPrefix a agent cache hs hc ht hmax] at hadd
  linarith

namespace PrefixCut

/-- Whether this cut creates a new component boundary. -/
public def hasSplit {cs} (cut : PrefixCut cs) : Bool :=
  match cut with
  | .start => false
  | .skip _ k => k.hasSplit
  | .split .. => true

@[simp] public theorem hasSplit_start (cs) : (start (cs := cs)).hasSplit = false := by rfl
@[simp] public theorem hasSplit_skip (c) {cs} (k : PrefixCut cs) :
    (skip c k).hasSplit = k.hasSplit := by rfl
@[simp] public theorem hasSplit_split (c cs z) : (split c cs z).hasSplit = true := by rfl

@[simp] public theorem hasSplit_nil (cut : PrefixCut []) : cut.hasSplit = false := by cases cut; rfl

end PrefixCut

/-- The scan uses no evaluations, and charges exactly one mark when it splits a component. -/
public theorem time_splitPrefix (cs : List Component) (target : ℝ) :
    Complexity[a, tape, splitPrefix agent cache cs target] =
      ⟨0, if Value[a, tape, splitPrefix agent cache cs target].hasSplit
        then 1 else 0⟩ := by
  induction cs generalizing target with
  | nil => simp [splitPrefix]; rfl
  | cons c cs ih =>
    by_cases hzero : target ≤ 0
    · simp [splitPrefix, hzero]; rfl
    by_cases hlt : target < cache c
    · simp [splitPrefix, hzero, hlt, (lt_of_not_ge hzero).ne']
    by_cases heq : target = cache c
    · simp only [splitPrefix, ite_eq_right hzero, ite_eq_right hlt, ite_eq_left heq,
        Replay.time_pure, Replay.eval_pure, PrefixCut.hasSplit]
      rfl
    simp only [splitPrefix, ite_eq_right hzero, ite_eq_right hlt, ite_eq_right heq,
      Replay.time_bind, Replay.time_pure, add_zero, Replay.eval_bind, Replay.eval_pure,
        PrefixCut.hasSplit, ih]

/-- The worst-case cost is one mark, regardless of the component count. -/
public theorem time_splitPrefix_le (cs : List Component) (target : ℝ) :
    Complexity[a, tape, splitPrefix agent cache cs target] ≤ ⟨0, 1⟩ := by
  rw [time_splitPrefix]
  split <;> exact ⟨le_rfl, by decide⟩

/-- At every cumulative component value the prefix can be cut without any query.
Zero-valued components may allow several boundaries with the same value. -/
public theorem time_splitPrefix_boundary (xs ys : List Component)
    (hn : ∀ c ∈ xs, 0 ≤ cache c) :
    Complexity[a, tape, splitPrefix agent cache (xs ++ ys) (xs.map cache).sum] = 0 := by
  induction xs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.forall_mem_cons] at hn
    have hsum : 0 ≤ (cs.map cache).sum := List.sum_nonneg (by simpa using hn.2)
    simp only [List.cons_append, List.map_cons, List.sum_cons, splitPrefix]
    split
    · exact Replay.time_pure ..
    rw [ite_eq_right (not_lt.mpr (le_add_of_nonneg_right hsum))]
    split
    · exact Replay.time_pure ..
    simpa only [Replay.time_bind, Replay.time_pure, add_zero, add_sub_cancel_left] using ih hn.2

/-- A target strictly inside a component's cached value costs one mark, even after a gap. -/
public theorem time_splitPrefix_interior (xs : List Component) (c : Component) (ys : List Component)
    (hn : ∀ d ∈ xs, 0 ≤ cache d) {t : ℝ} (ht : 0 < t) (hlt : t < cache c) :
    Complexity[a, tape, splitPrefix agent cache (xs ++ c :: ys) ((xs.map cache).sum + t)] =
      ⟨0, 1⟩ := by
  induction xs with
  | nil => simp [splitPrefix, ht.not_ge, ht.ne', hlt]
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at hn
    have hsum : 0 ≤ (ds.map cache).sum := List.sum_nonneg (by simpa using hn.2)
    have hpos : 0 < cache d + ((ds.map cache).sum + t) :=
      add_pos_of_nonneg_of_pos (hn.1) (add_pos_of_nonneg_of_pos hsum ht)
    have hgt : cache d < cache d + ((ds.map cache).sum + t) := by linarith
    simp only [List.cons_append, List.map_cons, List.sum_cons, add_assoc, splitPrefix,
      ite_eq_right hpos.not_ge, ite_eq_right hgt.not_gt, ite_eq_right hgt.ne',
      add_sub_cancel_left, Replay.time_bind, Replay.time_pure, add_zero, ih hn.2]

end EnvyFreeCake.Residue
