module

public import Envyfreecakecutting.SubCore.Program
import all Envyfreecakecutting.SubCore.Program
public import Envyfreecakecutting.Residue.SplitPrefix
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Correctness and cost of one-agent SubCore

Availability and the final tie rule concern labels. With valid cached values on the available
pieces, the selected suffix maximizes the agent's symbolic value, hence also its physical
value. Consequently it meets every benchmark attainable by an available suffix.
-/

namespace EnvyFreeCake.SubCore

open Algolean.Algorithms Residue MeasureTheory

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

public theorem eval_oneAgent_mem :
    (oneAgent agent cache pieces available h secondary).eval (RobertsonWebbModel a) ∈ available :=
  (favorite_spec available h _).1

@[simp] public theorem eval_oneAgent_singleton (label : ι) :
    (oneAgent agent cache pieces {label} (Finset.singleton_nonempty label) secondary).eval
      (RobertsonWebbModel a) = label :=
  Finset.mem_singleton.mp (eval_oneAgent_mem a agent cache pieces _ _ secondary)

/-- A second available label remains unallocated, even if its physical piece is empty. -/
public theorem exists_unallocated_oneAgent (hm : 1 < available.card) :
    ∃ label ∈ available, label ≠
      (oneAgent agent cache pieces available h secondary).eval (RobertsonWebbModel a) :=
  Finset.exists_mem_ne hm _

/-- Selection performs no marks or evaluations. -/
@[simp] public theorem time_oneAgent :
    (oneAgent agent cache pieces available h secondary).time (RobertsonWebbModel a) = 0 := by
  simp [oneAgent]

/-- The selected label maximizes symbolic value. Among tied favorites it is the least label. -/
public theorem oneAgent_spec [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    (ho : ∀ l ∈ available, Ordered (pieces l))
    (hc : ∀ l ∈ available, CacheCorrect (a.valFuns agent) (cache agent) (pieces l)) :
    let chosen := (oneAgent agent cache pieces available h secondary).eval (RobertsonWebbModel a)
    let value (l : ι) : SymbolicValue :=
      toLex (((a.valFuns agent).val : Measure UnitI).real (carrier (pieces l)), secondary l)
    ∀ label ∈ available, value label ≤ value chosen ∧ (value label = value chosen → chosen ≤ label) := by
  let score l := cachedScore (cache agent) (pieces l) (secondary l)
  have he l (hl : l ∈ available) : score l =
      toLex (((a.valFuns agent).val : Measure UnitI).real (carrier (pieces l)), secondary l) := by
    simp only [score, cachedScore, sum_cache_eq_measureReal _ (ho l hl) (hc l hl)]
  have hrun : (oneAgent agent cache pieces available h secondary).eval (RobertsonWebbModel a) =
      favorite score available h := rfl
  obtain ⟨hchosen, hbest⟩ := favorite_spec available h score
  rw [hrun]
  dsimp only
  intro label hl
  simpa only [he label hl, he _ hchosen] using hbest label hl

variable [NullSingletonClass ((a.valFuns agent).val : Measure UnitI)]
    (ho : ∀ l ∈ available, Ordered (pieces l))
    (hc : ∀ l ∈ available, CacheCorrect (a.valFuns agent) (cache agent) (pieces l))

include ho hc

/-- The agent weakly prefers its assigned suffix to every available alternative. -/
public theorem measureReal_le_oneAgent {label : ι} (hl : label ∈ available) :
    let chosen := (oneAgent agent cache pieces available h secondary).eval (RobertsonWebbModel a)
    ((a.valFuns agent).val : Measure UnitI).real (carrier (pieces label)) ≤
      ((a.valFuns agent).val : Measure UnitI).real (carrier (pieces chosen)) :=
  Prod.Lex.monotone_fst _ _ ((oneAgent_spec a agent cache pieces available h secondary ho hc label hl).1)

/-- A feasible physical benchmark is attained by the assigned suffix. -/
public theorem benchmark_le_oneAgent {benchmark : ℝ}
    (hb : ∃ label ∈ available,
      benchmark ≤ ((a.valFuns agent).val : Measure UnitI).real (carrier (pieces label))) :
    let chosen := (oneAgent agent cache pieces available h secondary).eval (RobertsonWebbModel a)
    benchmark ≤ ((a.valFuns agent).val : Measure UnitI).real (carrier (pieces chosen)) := by
  obtain ⟨label, hl, hle⟩ := hb
  exact hle.trans (measureReal_le_oneAgent a agent cache pieces available h secondary ho hc hl)

/-- A recursive caller can likewise pass a benchmark with inherited secondary coordinates. -/
public theorem symbolicBenchmark_le_oneAgent {benchmark : SymbolicValue}
    (hb : ∃ label ∈ available, benchmark ≤
      toLex (((a.valFuns agent).val : Measure UnitI).real (carrier (pieces label)), secondary label)) :
    let chosen := (oneAgent agent cache pieces available h secondary).eval (RobertsonWebbModel a)
    benchmark ≤ toLex (((a.valFuns agent).val : Measure UnitI).real (carrier (pieces chosen)),
      secondary chosen) := by
  obtain ⟨label, hl, hle⟩ := hb
  exact hle.trans (oneAgent_spec a agent cache pieces available h secondary ho hc label hl).1

end EnvyFreeCake.SubCore
