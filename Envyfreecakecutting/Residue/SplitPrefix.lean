module

public import Envyfreecakecutting.Residue.Program
import all Envyfreecakecutting.Residue.Program
public import Envyfreecakecutting.IntervalCut.Verification
import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Cutting a prefix of a disconnected residue

The cache contains one agent's value of each physical component. Whole components are
consumed using arithmetic on the cache. Only a strictly interior target needs a mark.
-/

namespace EnvyFreeCake.Residue

open Algolean.Algorithms MeasureTheory Set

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

@[simp] public theorem cacheCorrect_append {v cache xs ys} :
    CacheCorrect v cache (xs ++ ys) ↔ CacheCorrect v cache xs ∧ CacheCorrect v cache ys := by
  simp only [CacheCorrect, List.mem_append]
  grind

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
      (carrier (((splitPrefix agent cache cs target).eval (RobertsonWebbModel a)).prefix)) =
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
    · let z := (cutWithin agent c.left c.right target).eval (RobertsonWebbModel a)
      have hz : z ∈ Icc c.left c.right := eval_cutWithin_mem a agent c.le target
      have hproj : (projIcc c.left c.right c.le z : UnitI) = z := by
        simp [coe_projIcc, min_eq_right hz.2, max_eq_right hz.1]
      simp only [splitPrefix, ite_eq_right hzero, ite_eq_left hlt, Prog.eval_bind, Prog.eval_pure,
        PrefixCut.prefix_split, carrier_cons, carrier_nil, union_empty]
      rw [Component.measureReal_carrier _ v, Component.take_left, Component.take_right, hproj]
      exact intervalValue_eval_cutWithin a agent c.le ht (hval ▸ hlt.le)
    by_cases heq : target = cache c
    · simp only [splitPrefix, ite_eq_right hzero, ite_eq_right hlt, ite_eq_left heq, Prog.eval_pure,
        PrefixCut.prefix_skip, PrefixCut.prefix_start, carrier_cons, carrier_nil, union_empty]
      exact hmass.trans heq.symm
    let k := (splitPrefix agent cache cs (target - cache c)).eval (RobertsonWebbModel a)
    have hsub : carrier k.prefix ⊆ carrier cs :=
      k.carrier_prefix_union_suffix ▸ subset_union_left
    have htail : μ.real (carrier k.prefix) = target - cache c :=
      ih hs hc (by linarith) (by linarith)
    simp only [splitPrefix, ite_eq_right hzero, ite_eq_right hlt, ite_eq_right heq,
      Prog.eval_bind, Prog.eval_pure, PrefixCut.prefix_skip, carrier_cons]
    rw [measureReal_union (hb.disjoint.mono_right hsub) (measurableSet_carrier _), hmass, htail]
    ring

/-- The suffix retains exactly the original value less the value assigned to the prefix. -/
public theorem measureReal_suffix_splitPrefix
    [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    {cs : List Component} (hs : Ordered cs) (hc : CacheCorrect (a.valFuns agent) cache cs)
    {target : ℝ} (ht : 0 ≤ target)
    (hmax : target ≤ ((a.valFuns agent).val : Measure UnitI).real (carrier cs)) :
    ((a.valFuns agent).val : Measure UnitI).real
      (carrier (((splitPrefix agent cache cs target).eval (RobertsonWebbModel a)).suffix)) =
      ((a.valFuns agent).val : Measure UnitI).real (carrier cs) - target := by
  let k := (splitPrefix agent cache cs target).eval (RobertsonWebbModel a)
  rw [← k.carrier_prefix_union_suffix, measureReal_union (k.disjoint_prefix_suffix hs)
    (measurableSet_carrier k.suffix), measureReal_prefix_splitPrefix a agent cache hs hc ht hmax]
  ring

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

end PrefixCut

/-- The scan uses no evaluations, and charges exactly one mark when it splits a component. -/
@[simp] public theorem time_splitPrefix (cs : List Component) (target : ℝ) :
    (splitPrefix agent cache cs target).time (RobertsonWebbModel a) =
      ⟨0, if ((splitPrefix agent cache cs target).eval (RobertsonWebbModel a)).hasSplit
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
        Prog.time_pure, Prog.eval_pure, PrefixCut.hasSplit]
      rfl
    simp only [splitPrefix, ite_eq_right hzero, ite_eq_right hlt, ite_eq_right heq,
      Prog.time_bind, Prog.time_pure, add_zero, Prog.eval_bind, Prog.eval_pure, PrefixCut.hasSplit, ih]

/-- The worst-case cost is one mark, regardless of the component count. -/
public theorem time_splitPrefix_le (cs : List Component) (target : ℝ) :
    (splitPrefix agent cache cs target).time (RobertsonWebbModel a) ≤ ⟨0, 1⟩ := by
  rw [time_splitPrefix]
  split <;> exact ⟨le_rfl, by decide⟩

/-- At every cumulative component value the prefix can be cut without any query.
Zero-valued components may allow several boundaries with the same value. -/
public theorem time_splitPrefix_boundary (xs ys : List Component)
    (hn : ∀ c ∈ xs, 0 ≤ cache c) :
    (splitPrefix agent cache (xs ++ ys) (xs.map cache).sum).time (RobertsonWebbModel a) = 0 := by
  induction xs with
  | nil => simp
  | cons c cs ih =>
    have htail : ∀ d ∈ cs, 0 ≤ cache d := fun d hd ↦ hn d (List.mem_cons_of_mem _ hd)
    have hsum : 0 ≤ (cs.map cache).sum := List.sum_nonneg fun r hr ↦ by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
      exact htail d hd
    simp only [List.cons_append, List.map_cons, List.sum_cons, splitPrefix]
    split
    · exact Prog.time_pure _ _
    rw [ite_eq_right (not_lt.mpr (le_add_of_nonneg_right hsum))]
    split
    · exact Prog.time_pure _ _
    simpa only [Prog.time_bind, Prog.time_pure, add_zero, add_sub_cancel_left] using ih htail

/-- A target strictly inside a component's cached value costs one mark, even after a gap. -/
public theorem time_splitPrefix_interior (xs : List Component) (c : Component) (ys : List Component)
    (hn : ∀ d ∈ xs, 0 ≤ cache d) {t : ℝ} (ht : 0 < t) (hlt : t < cache c) :
    (splitPrefix agent cache (xs ++ c :: ys) ((xs.map cache).sum + t)).time
      (RobertsonWebbModel a) = ⟨0, 1⟩ := by
  induction xs with
  | nil => simp [splitPrefix, ht.not_ge, ht.ne', hlt]
  | cons d ds ih =>
    have htail : ∀ e ∈ ds, 0 ≤ cache e := fun e he ↦ hn e (List.mem_cons_of_mem _ he)
    have hsum : 0 ≤ (ds.map cache).sum := List.sum_nonneg fun r hr ↦ by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      exact htail e he
    have hpos : 0 < cache d + ((ds.map cache).sum + t) :=
      add_pos_of_nonneg_of_pos (hn d List.mem_cons_self) (add_pos_of_nonneg_of_pos hsum ht)
    have hgt : cache d < cache d + ((ds.map cache).sum + t) := by linarith
    simp only [List.cons_append, List.map_cons, List.sum_cons, add_assoc, splitPrefix,
      ite_eq_right hpos.not_ge, ite_eq_right hgt.not_gt, ite_eq_right hgt.ne',
      add_sub_cancel_left, Prog.time_bind, Prog.time_pure, add_zero, ih htail]

end EnvyFreeCake.Residue
