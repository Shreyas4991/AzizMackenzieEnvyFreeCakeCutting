/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Core.Sweep.Shrinkage
public import Envyfreecakecutting.Allocation.Domination
public import Envyfreecakecutting.GoLeft.Program
public import Envyfreecakecutting.Extraction.Verification

/-!
# Turning a lead into domination after GoLeft

Suppose an outsider's lead over a group member covers a fixed fraction of the cake present
before extraction. Two blocks of Core calls per cutter reduce the remaining cake to at most
that fraction. The outsider then prefers their own award even if the group member gets all
the remaining cake.
-/

namespace EnvyFreeCake.GoLeft

open Algolean.Algorithms MeasureTheory Core.Sweep Extraction Residue Set

variable {tape : List UnitI}

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}
variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

/-- After separation, the actual two-block sweep converts all the stated leads to domination
at once and keeps the allocation envy-free. -/
public theorem dominates_after_blocks (hn : 1 < n) (block : ℕ) {d : Division n}
    (valid : d.rest.Valid a) (group : Finset (Fin n)) {cake reference : Set UnitI}
    (part : Allocation.Partitions d.allocation (carrier d.rest.components) cake)
    (fair : EF ⟨d.allocation, a.valFuns⟩) (sub : carrier d.rest.components ⊆ reference)
    (lead : ∀ i ∉ group, ∀ j ∈ group, let μ : Measure UnitI := (a.valFuns i).val
      ((((n : ℝ) - 2) / n) ^ block) ^ 2 * μ.real reference ≤
        μ.real (d.allocation.alloc i) - μ.real (d.allocation.alloc j)) :
    ∃ r, Value[a, tape, iterate (cutterBlocks n (2 * block)) d.rest.cache d.rest.components] =
      some r ∧
      let A := Allocation.union d.allocation r.allocation
      Allocation.Partitions A (carrier r.residue) cake ∧ EF ⟨A, a.valFuns⟩ ∧
      ∀ i ∉ group, ∀ j ∈ group, Allocation.Dominates ⟨A, a.valFuns⟩ i j (carrier r.residue) := by
  obtain ⟨r, hr, h⟩ := iterate_spec (tape := tape)
    (cutterBlocks n (2 * block)) _ _ valid.ordered valid.cached
  have sep i := (part.disjointResidue i).mono_right (h.share_subset i)
  refine ⟨r, hr, part.union h.toPartitions, Allocation.ef_union fair h.envyFree sep, ?_⟩
  intro i hi j hj
  apply Allocation.Dominates.union_of_efAgents _ (h.envyFree i j) (sep i) (sep j)
  apply Allocation.dominates_iff.mpr
  have bound := residue_value_iterate_le i hn _ _ _ valid.ordered valid.cached hr
  simp only [count_cutterBlocks, Nat.mul_comm 2 block, pow_mul] at bound
  exact bound.trans ((mul_le_mul_of_nonneg_left (measureReal_mono sub) (sq_nonneg _)).trans
    (lead i hi j hj))

end EnvyFreeCake.GoLeft
