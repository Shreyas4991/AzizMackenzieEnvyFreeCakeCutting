module

public import Envyfreecakecutting.SubCore.Trim.Program
import all Envyfreecakecutting.SubCore.Trim.Program
public import Envyfreecakecutting.Residue.Cache

/-!
# What one trim guarantees

When SubCore places a mark, the agent making it values the right-hand portion at the target.
Each observing agent ranks the new portion between the two neighboring portions once ties are
taken into account. The stored interval values remain correct, and one trim costs at most one
mark query and one evaluation per observing agent.
-/

namespace EnvyFreeCake.Residue.PrefixCut

@[simp] public theorem prefix_finish (cs : List Component) : (finish cs).prefix = cs := by
  induction cs <;> simp [finish, *]

@[simp] public theorem suffix_finish (cs : List Component) : (finish cs).suffix = [] := by
  induction cs <;> simp [finish, *]

@[simp] public theorem hasSplit_finish (cs : List Component) : (finish cs).hasSplit = false := by
  induction cs <;> simp [finish, *]

end EnvyFreeCake.Residue.PrefixCut

namespace EnvyFreeCake.SubCore

open Algolean.Algorithms MeasureTheory Residue

variable {α : Type} [DecidableEq α] (a : AllocInstance α UnitI) (agent : α)

section Rows

variable (agents : List α)
    (cache : α → Component → ℝ) {cs : List Component}

private theorem eval_refreshRows (cut : PrefixCut cs) (i : α) :
    Value[a, refreshRows cut agents cache] i =
      if i ∈ agents then Value[a, cut.refreshCache i (cache i)] else cache i := by
  induction agents with
  | nil => simp [refreshRows]
  | cons j js ih =>
    by_cases h : i = j
    · subst j
      simp [refreshRows]
    · simp [refreshRows, h, ih]

private theorem time_refreshRows (cut : PrefixCut cs) :
    Complexity[a, refreshRows cut agents cache] = ⟨if cut.hasSplit then agents.length else 0, 0⟩ := by
  induction agents with
  | nil => simp [refreshRows]; rfl
  | cons i agents ih =>
    simp only [refreshRows, Prog.time_bind, Prog.time_pure, add_zero, PrefixCut.time_refreshCache, ih]
    cases cut.hasSplit <;> ext <;> simp [Nat.add_comm]

end Rows

variable (agents : Finset α) (cache : α → Component → ℝ) (gap : List Component) (lower target : ℝ)

public theorem time_trimGap :
    let cut := Value[a, trimGap agent agents cache gap lower target].cut
    Complexity[a, trimGap agent agents cache gap lower target] =
      if cut.hasSplit then ⟨agents.card, 1⟩ else 0 := by
  simp only [trimGap]
  split
  · simp
  split
  · simp
  simp only [Prog.time_bind, Prog.time_pure, add_zero, Prog.eval_bind, Prog.eval_pure,
    time_refreshRows, time_splitPrefix, Finset.length_toList]
  split <;> ext <;> simp

/-- The upper endpoint takes precedence if both neighbors have the target's real value. -/
@[simp] public theorem trimGap_upper :
    trimGap agent agents cache gap lower ((gap.map (cache agent)).sum + lower) =
      pure ⟨.start, cache⟩ := by simp [trimGap]

@[simp] public theorem trimGap_lower (h : (gap.map (cache agent)).sum ≠ 0) :
    trimGap agent agents cache gap lower lower = pure ⟨.finish gap, cache⟩ := by
  simp [trimGap, h]

public theorem time_trimGap_le :
    Complexity[a, trimGap agent agents cache gap lower target] ≤ ⟨agents.card, 1⟩ := by
  rw [time_trimGap]
  split
  · exact le_rfl
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- The suffix of the gap together with the old shorter suffix meets the physical target. -/
public theorem trimGap_value [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    (ho : Ordered gap) (hc : CacheCorrect (a.valFuns agent) (cache agent) gap)
    (hl : lower ≤ target)
    (hu : target ≤ ((a.valFuns agent).val : Measure UnitI).real (carrier gap) + lower) :
    let cut := Value[a, trimGap agent agents cache gap lower target].cut
    ((a.valFuns agent).val : Measure UnitI).real (carrier cut.suffix) + lower = target := by
  have he := sum_cache_eq_measureReal _ ho hc
  simp only [trimGap, he]
  split
  · simpa
  split
  · simpa
  simp only [Prog.eval_bind, Prog.eval_pure]
  rw [measureReal_suffix_splitPrefix a agent _ ho hc (by linarith) (by linarith)]
  ring

/-- Both children in the refined gap have valid entries for every maintained agent. -/
public theorem trimGap_cacheCorrect (i : α) (hi : i ∈ agents)
    [NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (hc : CacheCorrect (a.valFuns i) (cache i) gap) :
    let result := Value[a, trimGap agent agents cache gap lower target]
    CacheCorrect (a.valFuns i) (result.cache i) (result.cut.prefix ++ result.cut.suffix) := by
  simp only [trimGap]
  split
  · simpa
  split
  · simpa
  simp only [Prog.eval_bind, Prog.eval_pure, eval_refreshRows, Finset.mem_toList, ite_eq_left hi]
  exact PrefixCut.cacheCorrect_refreshCache a i _ _ hc

variable (lo hi : α → SymbolicValue) (b : SymbolicValue)

@[simp] public theorem physical_retained (i : α) (x : SymbolicValue) :
    (ofLex (retained agent i x b)).1 = (ofLex x).1 := by
  by_cases h : i = agent <;> simp [retained, h]

@[simp] public theorem length_retained (i : α) (x : SymbolicValue) :
    (ofLex (retained agent i x b)).2.length = (ofLex x).2.length + 1 := by
  by_cases h : i = agent <;> simp [retained, h]

public theorem length_placeTrim (i : α)
    (hl : (ofLex (lo i)).2.length = (ofLex b).2.length)
    (hu : (ofLex (hi i)).2.length = (ofLex b).2.length) :
    (ofLex (Value[a, placeTrim agent agents cache gap lo hi b].value i)).2.length =
      (ofLex b).2.length + 1 := by
  by_cases he : i = agent
  · simp [placeTrim, he]
  · simp [placeTrim, he, SymbolicValue.length_between _ _ _ (hl.trans hu.symm), hl]

/-- One mark and at most one Evaluate per maintained row, including symbolic operations. -/
public theorem time_placeTrim_le :
    Complexity[a, placeTrim agent agents cache gap lo hi b] ≤ ⟨agents.card, 1⟩ := by
  simpa [placeTrim, Prog.time_bind] using
    time_trimGap_le a agent agents cache gap (ofLex (lo agent)).1 (ofLex b).1

/-- Symbolic marks on a physically empty input incur no Robertson–Webb queries. -/
@[simp] public theorem time_placeTrim_nil :
    Complexity[a, placeTrim agent agents cache [] lo hi b] = 0 := by
  simp only [placeTrim, Prog.time_bind, Prog.time_pure, add_zero, time_trimGap]
  simp

@[simp] public theorem placeTrim_value_self :
    Value[a, placeTrim agent agents cache gap lo hi b].value agent = b.extend 0 := by
  simp [placeTrim]

public theorem placeTrim_cacheCorrect (i : α) (hi' : i ∈ agents)
    [NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (hc : CacheCorrect (a.valFuns i) (cache i) gap) :
    let mark := Value[a, placeTrim agent agents cache gap lo hi b]
    CacheCorrect (a.valFuns i) (mark.cache i) (mark.cut.prefix ++ mark.cut.suffix) := by
  simpa [placeTrim] using trimGap_cacheCorrect a agent agents cache gap _ _ i hi' hc

/-- A new entry leaves the cache correct on earlier elementary intervals and on other labels. -/
public theorem placeTrim_cacheCorrect_of_cacheCorrect (i : α) (hi' : i ∈ agents)
    [NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (hc : CacheCorrect (a.valFuns i) (cache i) gap) {ds : List Component}
    (hd : CacheCorrect (a.valFuns i) (cache i) ds) :
    CacheCorrect (a.valFuns i) (Value[a, placeTrim agent agents cache gap lo hi b].cache i) ds := by
  simp only [placeTrim, Prog.eval_bind, Prog.eval_pure, trimGap]
  split
  · simpa
  split
  · simpa
  simp only [Prog.eval_bind, Prog.eval_pure, eval_refreshRows, Finset.mem_toList, ite_eq_left hi']
  exact PrefixCut.cacheCorrect_refreshCache_of_cacheCorrect a i _ _ hc hd

/-- The refreshed cache computes the value of the suffix left by a physical trim. -/
public theorem sum_suffix_trimGap (i : α) (hi : i ∈ agents)
    [NullSingletonClass ((a.valFuns i).val : Measure UnitI)] (ho : Ordered gap)
    (hc : CacheCorrect (a.valFuns i) (cache i) gap) :
    let r := Value[a, trimGap agent agents cache gap lower target]
    (r.cut.suffix.map (r.cache i)).sum = ((a.valFuns i).val : Measure UnitI).real (carrier r.cut.suffix) :=
  sum_cache_eq_measureReal _ (PrefixCut.ordered_suffix _ ho)
    (cacheCorrect_append.mp (trimGap_cacheCorrect a agent agents cache gap lower target i hi hc)).2

/-- Every maintained row agrees with the physical suffix. For the marking agent this also
proves that the physical part of the benchmark was attained. -/
public theorem placeTrim_physical (i : α) (hi' : i ∈ agents)
    [NullSingletonClass ((a.valFuns i).val : Measure UnitI)] (ho : Ordered gap)
    (hc : CacheCorrect (a.valFuns i) (cache i) gap)
    (hgap : (ofLex (hi i)).1 =
      ((a.valFuns i).val : Measure UnitI).real (carrier gap) + (ofLex (lo i)).1)
    (hl : lo agent < b) (hu : b ≤ hi agent) :
    let mark := Value[a, placeTrim agent agents cache gap lo hi b]
    (ofLex (mark.value i)).1 =
      ((a.valFuns i).val : Measure UnitI).real (carrier mark.cut.suffix) + (ofLex (lo i)).1 := by
  by_cases he : i = agent
  · subst i
    have hl' := Prod.Lex.monotone_fst _ _ hl.le
    have hu' := Prod.Lex.monotone_fst _ _ hu
    rw [hgap] at hu'
    simpa [placeTrim, SymbolicValue.physical_extend] using
      (trimGap_value a agent agents cache gap _ _ ho hc hl' hu').symm
  · simp [placeTrim, he, sum_suffix_trimGap a agent agents cache gap _ _ i hi' ho hc]

/-- The mark occupies a strictly new list position for every observer, including when both
physical endpoints coincide. The target lies strictly above the lower entry before refinement. -/
public theorem placeTrim_between (i : α) (hi' : i ∈ agents)
    [NullSingletonClass ((a.valFuns i).val : Measure UnitI)] (ho : Ordered gap)
    (hc : CacheCorrect (a.valFuns i) (cache i) gap)
    (hgap : (ofLex (hi i)).1 =
      ((a.valFuns i).val : Measure UnitI).real (carrier gap) + (ofLex (lo i)).1)
    (hd : (ofLex (lo i)).2.length = (ofLex (hi i)).2.length)
    (hdb : (ofLex b).2.length = (ofLex (hi agent)).2.length)
    (horder : lo i < hi i) (hl : lo agent < b) (hu : b ≤ hi agent) :
    let mark := Value[a, placeTrim agent agents cache gap lo hi b]
    retained agent i (lo i) b < mark.value i ∧ mark.value i < retained agent i (hi i) b := by
  by_cases he : i = agent
  · subst i
    simp only [retained, ite_true, placeTrim_value_self, SymbolicValue.refine_of_ne hl.ne]
    exact ⟨SymbolicValue.extend_lt_extend (hd.trans hdb.symm) hl _ _,
      SymbolicValue.extend_lt_refine hdb hu⟩
  · let r := Value[a, trimGap agent agents cache gap (ofLex (lo agent)).1 (ofLex b).1]
    have hs := sum_suffix_trimGap a agent agents cache gap (ofLex (lo agent)).1 (ofLex b).1 i hi' ho hc
    simp only [placeTrim, Prog.eval_bind, Prog.eval_pure, retained, ite_eq_right he]
    apply SymbolicValue.between_spec hd horder
    · rw [hs]; exact le_add_of_nonneg_left measureReal_nonneg
    · rw [hs, hgap]; exact add_le_add_left (measureReal_mono r.cut.carrier_suffix_subset) _

end EnvyFreeCake.SubCore
