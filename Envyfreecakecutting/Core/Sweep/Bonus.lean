/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Allocation.Domination
public import Envyfreecakecutting.Core.Sweep.Shrinkage
public import Envyfreecakecutting.Core.Verification
import all Envyfreecakecutting.Core.Sweep.Program
import all Envyfreecakecutting.Core.Sweep.Verification

/-!
# When a bonus in one Core round gives domination

An agent's bonus in one round is how much more they value their share than another agent's
share. Earlier and later rounds are envy-free, so the difference can only grow when the
awards are combined. Once the final residue is worth at most that bonus, the first agent
dominates the second.
-/

namespace EnvyFreeCake.Core.Sweep

open Algolean.Algorithms MeasureTheory Residue

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}
variable {cache : Fin n → Component → ℝ} {cs : List Component}

variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
variable {before after : List (Fin n)} {cutter : Fin n} {pre final : Result n}
variable {round : Core.Result n}
variable (ordered : Ordered cs) (cached : ∀ i, CacheCorrect (a.valFuns i) (cache i) cs)
variable (first : Value[a, tape, iterate before cache cs] = some pre)
variable (chosen : Value[a, Replay.remaining first,
    Core.run cutter pre.cache pre.residue] = some round)
variable (whole : Value[a, tape, iterate (before ++ cutter :: after) cache cs] = some final)

include ordered cached first chosen whole in
/-- The bonus in any specified round is a lower bound for the difference between the
agent's values of the two accumulated shares. -/
public theorem bonus_le_value_sub (agent other : Fin n) :
    let μ : Measure UnitI := (a.valFuns agent).val
    round.bonus agent other ≤
      μ.real (final.allocation.alloc agent) - μ.real (final.allocation.alloc other) := by
  obtain ⟨_, hp, p⟩ := iterate_spec (tape := tape) before cache cs ordered cached
  obtain rfl := Option.some.inj (first.symm.trans hp)
  obtain ⟨_, hr, r⟩ := Core.run_spec (tape := Replay.remaining first)
    a cutter pre.cache pre.residue p.ordered p.cached
  obtain rfl := Option.some.inj (chosen.symm.trans hr)
  obtain ⟨tail, ht, t⟩ := iterate_spec (tape := Replay.remaining chosen)
    after round.history.cache round.residue r.ordered r.cached
  have rest : Value[a, Replay.remaining first, iterate (cutter :: after) pre.cache pre.residue] =
      some (combine round tail) := by simp only [iterate_cons,
        Replay.eval_bind, chosen, ht, Replay.eval_pure]
  obtain rfl := Option.some.inj (whole.symm.trans (iterate_append first rest))
  have restSpec := combine_spec r t
  have sep i := (p.disjointResidue i).mono_right (restSpec.share_subset i)
  have sep' i := (r.disjointResidue i).mono_right (t.share_subset i)
  dsimp only
  rw [r.bonus_eq, Allocation.measureReal_alloc_union _ (sep agent),
    Allocation.measureReal_alloc_union _ (sep other)]
  dsimp only [combine]
  rw [Allocation.measureReal_alloc_union _ (sep' agent),
    Allocation.measureReal_alloc_union _ (sep' other)]
  linarith [Allocation.ef_iff_measureReal.mp p.envyFree agent other,
    Allocation.ef_iff_measureReal.mp t.envyFree agent other]

include ordered cached first chosen whole in
/-- A bonus that covers the final residue gives domination in the accumulated allocation. -/
public theorem dominates_of_residue_le_bonus (agent other : Fin n)
    (covers : ((a.valFuns agent).val : Measure UnitI).real (carrier final.residue) ≤
      round.bonus agent other) :
    Allocation.Dominates ⟨final.allocation, a.valFuns⟩ agent other (carrier final.residue) :=
  Allocation.dominates_iff.mpr (covers.trans
    (bonus_le_value_sub ordered cached first chosen whole agent other))

include ordered cached first chosen whole in
/-- It suffices that the bound from counting the agent's cutter turns fits within one bonus. -/
public theorem dominates_of_shrinkage_le_bonus (hn : 1 < n) (agent other : Fin n)
    (covers : (((n : ℝ) - 2) / n) ^ (before ++ cutter :: after).count agent *
      ((a.valFuns agent).val : Measure UnitI).real (carrier cs) ≤ round.bonus agent other) :
    Allocation.Dominates ⟨final.allocation, a.valFuns⟩ agent other (carrier final.residue) :=
  dominates_of_residue_le_bonus ordered cached first chosen whole agent other
    ((residue_value_iterate_le agent hn _ cache cs ordered cached whole).trans covers)

end EnvyFreeCake.Core.Sweep
