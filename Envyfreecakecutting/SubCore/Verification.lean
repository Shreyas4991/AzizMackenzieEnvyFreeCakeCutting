/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.SubCore.Program
import all Envyfreecakecutting.SubCore.Program
public import Envyfreecakecutting.Residue.SplitPrefix
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold

/-!
# When SubCore can assign a favorite immediately

With correct stored values, the selected piece meets every minimum value the agent could obtain
from an available piece. If the favorite is free, the agent can take it whole while preserving
the earlier participants' fairness guarantees. Choosing the favorite and assigning it in this
case require no new queries.
-/

namespace EnvyFreeCake.SubCore

open Algolean.Algorithms Residue MeasureTheory

section OneAgent

variable {α ι : Type} [LinearOrder ι] (a : AllocInstance α UnitI) (agent : α)
    (cache : α → Component → ℝ) (pieces : ι → List Component)
    (available : Finset ι) (h : available.Nonempty) (secondary : ι → List ℚ)

private theorem favorite_spec (score : ι → SymbolicValue) :
    let chosen := favorite score available h
    chosen ∈ available ∧ ∀ label ∈ available,
      score label ≤ score chosen ∧ (score label = score chosen → chosen ≤ label) := by
  let top := available.sup' h score
  let favorites := available.filter fun l ↦ score l = top
  have hm : favorite score available h ∈ favorites := Finset.min'_mem _ _
  obtain ⟨hc, htop⟩ := Finset.mem_filter.mp hm
  refine ⟨hc, fun label hl ↦ ⟨htop ▸ Finset.le_sup' score hl, fun he ↦ ?_⟩⟩
  exact Finset.min'_le favorites label (Finset.mem_filter.mpr ⟨hl, he.trans htop⟩)

@[simp] public theorem eval_oneAgent_mem :
    Value[a, oneAgent agent cache pieces available h secondary] ∈ available :=
  (favorite_spec available h _).1

grind_pattern eval_oneAgent_mem => Value[a, oneAgent agent cache pieces available h secondary]

@[simp] public theorem eval_oneAgent_singleton (label : ι) :
    Value[a, oneAgent agent cache pieces {label} (Finset.singleton_nonempty label) secondary] =
      label :=
  Finset.mem_singleton.mp (eval_oneAgent_mem a agent cache pieces _ _ secondary)

/-- A second available label remains unallocated, even if its physical piece is empty. -/
public theorem exists_unallocated_oneAgent (hm : 1 < available.card) :
    ∃ label ∈ available, label ≠ Value[a, oneAgent agent cache pieces available h secondary] :=
  Finset.exists_mem_ne hm _

/-- Selection performs no marks or evaluations. -/
@[simp] public theorem time_oneAgent :
    Complexity[a, oneAgent agent cache pieces available h secondary] = 0 := by
  simp [oneAgent]

/-- The selected label maximizes symbolic value. Among tied favorites it is the least label. -/
public theorem oneAgent_spec [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    (ho : ∀ l ∈ available, Ordered (pieces l))
    (hc : ∀ l ∈ available, CacheCorrect (a.valFuns agent) (cache agent) (pieces l)) :
    let chosen := Value[a, oneAgent agent cache pieces available h secondary]
    let value (l : ι) : SymbolicValue :=
      toLex (((a.valFuns agent).val : Measure UnitI).real (carrier (pieces l)), secondary l)
    ∀ label ∈ available, value label ≤ value chosen ∧
      (value label = value chosen → chosen ≤ label) := by
  let score l := cachedScore (cache agent) (pieces l) (secondary l)
  have he l (hl : l ∈ available) : score l =
      toLex (((a.valFuns agent).val : Measure UnitI).real (carrier (pieces l)), secondary l) := by
    simp only [score, cachedScore, sum_cache_eq_measureReal _ (ho l hl) (hc l hl)]
  obtain ⟨hchosen, hbest⟩ := favorite_spec available h score
  simp only [oneAgent, Prog.eval_pure]
  intro label hl
  simpa only [he label hl, he _ hchosen] using hbest label hl

variable [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    (ho : ∀ l ∈ available, Ordered (pieces l))
    (hc : ∀ l ∈ available, CacheCorrect (a.valFuns agent) (cache agent) (pieces l))

include ho hc

/-- The agent weakly prefers its assigned suffix to every available alternative. -/
public theorem measureReal_le_oneAgent {label : ι} (hl : label ∈ available) :
    let chosen := Value[a, oneAgent agent cache pieces available h secondary]
    ((a.valFuns agent).val : Measure UnitI).real (carrier (pieces label)) ≤
      ((a.valFuns agent).val : Measure UnitI).real (carrier (pieces chosen)) :=
  Prod.Lex.monotone_fst _ _
    ((oneAgent_spec a agent cache pieces available h secondary ho hc label hl).1)

/-- A feasible physical benchmark is attained by the assigned suffix. -/
public theorem benchmark_le_oneAgent {benchmark : ℝ}
    (hb : ∃ label ∈ available,
      benchmark ≤ ((a.valFuns agent).val : Measure UnitI).real (carrier (pieces label))) :
    let chosen := Value[a, oneAgent agent cache pieces available h secondary]
    benchmark ≤ ((a.valFuns agent).val : Measure UnitI).real (carrier (pieces chosen)) := by
  obtain ⟨label, hl, hle⟩ := hb
  exact hle.trans (measureReal_le_oneAgent a agent cache pieces available h secondary ho hc hl)

/-- A recursive caller can likewise pass a benchmark with inherited secondary coordinates. -/
public theorem symbolicBenchmark_le_oneAgent {benchmark : SymbolicValue}
    (hb : ∃ label ∈ available, benchmark ≤
      toLex (((a.valFuns agent).val : Measure UnitI).real (carrier (pieces label)),
        secondary label)) :
    let chosen := Value[a, oneAgent agent cache pieces available h secondary]
    benchmark ≤ toLex (((a.valFuns agent).val : Measure UnitI).real (carrier (pieces chosen)),
      secondary chosen) := by
  obtain ⟨label, hl, hle⟩ := hb
  exact hle.trans (oneAgent_spec a agent cache pieces available h secondary ho hc label hl).1

end OneAgent

variable {α ι : Type} [LinearOrder ι]
    (a : AllocInstance α UnitI) (agent : α) (cache : α → Component → ℝ)
    (pieces : ι → List Component) (available : Finset ι) (h : available.Nonempty)
    (secondary : α → ι → List ℚ)

/-- Assigning the one agent its selected whole piece gives a neat allocation and meets
any benchmark witnessed by a whole input piece. -/
public theorem oneAgent_contract [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    (ho : ∀ l ∈ available, Ordered (pieces l))
    (hc : ∀ l ∈ available, CacheCorrect (a.valFuns agent) (cache agent) (pieces l))
    (benchmark : α → SymbolicValue)
    (hb : ∃ l ∈ available, benchmark agent ≤ (Share.whole pieces secondary l).value a agent) :
    let chosen := Value[a, oneAgent agent cache pieces available h (secondary agent)]
    let assign := fun _ : α ↦ Share.whole pieces secondary chosen
    Neat a secondary available {agent} assign ∧
      MeetsBenchmarks a benchmark {agent} assign ∧ HasWhole secondary {agent} assign := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp
  · simp
  · intro i hi l hl _
    obtain rfl := Finset.mem_singleton.mp hi
    simpa using (oneAgent_spec a i cache pieces available h (secondary i) ho hc l hl).1
  · intros
    exact le_rfl
  · apply meetsBenchmarks_iff.mpr
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    simpa using symbolicBenchmark_le_oneAgent a i cache pieces available h (secondary i)
      ho hc (by simpa using hb)
  · exact hasWhole_iff.mpr ⟨agent, Finset.mem_singleton_self _, by simp⟩

variable [DecidableEq α] (agents : Finset α) (assign : α → Share α pieces)

/-- The branch decision and assignment use only the cache, even when the favorite is contested. -/
@[simp] public theorem time_insertIfFree :
    Complexity[a, insertIfFree agent cache pieces available h secondary agents assign] = 0 := by
  simp only [insertIfFree, Prog.time_bind, time_oneAgent, zero_add]
  split <;> simp

/-- An occupied favorite triggers the contested branch, even if a lower-ranked label is free. -/
@[simp] public theorem eval_insertIfFree_of_mem
    (hm : Value[a, oneAgent agent cache pieces available h (secondary agent)]
      ∈ occupied agents assign) :
    let chosen := Value[a, oneAgent agent cache pieces available h (secondary agent)]
    Value[a, insertIfFree agent cache pieces available h secondary agents assign] =
      .contested chosen := by
  simp only [insertIfFree, Prog.eval_bind, decide_eq_true hm, Prog.eval_pure]

/-- A free favorite is assigned whole to the incoming agent. -/
@[simp] public theorem eval_insertIfFree_of_notMem
    (hm : Value[a, oneAgent agent cache pieces available h (secondary agent)]
      ∉ occupied agents assign) :
    let chosen := Value[a, oneAgent agent cache pieces available h (secondary agent)]
    Value[a, insertIfFree agent cache pieces available h secondary agents assign] =
      .assigned (Function.update assign agent (Share.whole pieces secondary chosen)) := by
  simp only [insertIfFree, Prog.eval_bind, decide_eq_false hm, Prog.eval_pure]

/-- Successful insertion preserves neatness and all benchmarks, and gives a whole piece
to the incoming agent. The suffix bound uses the inherited symbolic order. -/
public theorem insertIfFree_spec [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    (hfresh : agent ∉ agents) (hneat : Neat a secondary available agents assign)
    (hwhole : ∀ i ∈ agents, (assign i).value a agent ≤
      (Share.whole pieces secondary (assign i).label).value a agent)
    (ho : ∀ l ∈ available, Ordered (pieces l))
    (hc : ∀ l ∈ available, CacheCorrect (a.valFuns agent) (cache agent) (pieces l))
    (benchmark : α → SymbolicValue) (hbench : MeetsBenchmarks a benchmark agents assign)
    (hb : ∃ l ∈ available, benchmark agent ≤ (Share.whole pieces secondary l).value a agent)
    {result : α → Share α pieces}
    (hrun : Value[a, insertIfFree agent cache pieces available h secondary agents assign] =
      .assigned result) :
    Neat a secondary available (insert agent agents) result ∧
      MeetsBenchmarks a benchmark (insert agent agents) result ∧
      HasWhole secondary (insert agent agents) result := by
  let chosen := Value[a, oneAgent agent cache pieces available h (secondary agent)]
  have hfree : chosen ∉ occupied agents assign := by
    intro hm
    rw [eval_insertIfFree_of_mem a agent cache pieces available h secondary agents
      assign hm] at hrun
    contradiction
  have he := eval_insertIfFree_of_notMem a agent cache pieces available h secondary
      agents assign hfree
  rw [hrun] at he
  cases Insertion.assigned.inj he
  have hbest (l) (hl : l ∈ available) : (Share.whole pieces secondary l).value a agent ≤
      (Share.whole pieces secondary chosen).value a agent := by
    simpa [chosen] using
      (oneAgent_spec a agent cache pieces available h (secondary agent) ho hc l hl).1
  refine ⟨hneat.insert_whole hfresh (eval_oneAgent_mem ..) hfree hbest hwhole, ?_, ?_⟩
  · apply meetsBenchmarks_iff.mpr
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · obtain ⟨l, hl, hle⟩ := hb
      simpa using hle.trans (hbest l hl)
    · have hne : i ≠ agent := fun he ↦ hfresh (he ▸ hi)
      simpa [hne] using meetsBenchmarks_iff.mp hbench i hi
  · exact hasWhole_iff.mpr ⟨agent, Finset.mem_insert_self _ _, by simp⟩

end EnvyFreeCake.SubCore
