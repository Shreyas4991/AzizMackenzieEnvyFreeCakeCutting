/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Main.Groups
import Envyfreecakecutting.Allocation.Domination
import Envyfreecakecutting.Discrepancy.Separation
import all Envyfreecakecutting.GoLeft.Accounting
import all Envyfreecakecutting.Main.Program
import all Envyfreecakecutting.Main.Separation.Verification

/-!
# Completing the two branches of Main

After domination only one group gets more cake. After a dispute both groups divide
their own pieces. In each case the new awards complete the partition and preserve
envy-freeness across groups.
-/

namespace EnvyFreeCake

open Algolean.Algorithms MeasureTheory Allocation Extraction GoLeft Residue Set

variable {tape : List UnitI}

variable {α : Type} {n : ℕ} {a : AllocInstance (Fin n) UnitI} {source : AllocInstance α UnitI}
variable {p strip rest : Piece n} {group : Finset (Fin n)} {A B C : Alloc (Fin n) UnitI}

/-- The sorted list enumerates the members of a nonempty proper group exactly once. -/
public theorem GoLeft.Share.Correct.divide_group {share : Share n α}
    (correct : share.Correct a source) (ne : group.Nonempty) (proper : group ≠ Finset.univ)
    (valid : p.Valid a) :
    GroupDivision a group (carrier p.components) Value[source, tape, share group.sort p] := by
  have lt : group.card < n := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr proper)
  have size : group.sort.length < n := by simpa using lt
  have live : group.sort ≠ [] := List.length_pos_iff.mp (by simpa using ne.card_pos)
  have h := correct (tape := tape) group.sort (Finset.sort_nodup ..) live size p valid
  rw [Finset.sort_toFinset] at h
  exact h

namespace Main.Separation

public theorem DominatedDivision.complete {d : Division n} (h : DominatedDivision a p group d)
    (extra : GroupDivision a group (carrier d.rest.components) B) :
    FairPartition a.valFuns (Allocation.union d.allocation B) ∅ (carrier p.components) :=
  ⟨h.allocation.toPartitions.union extra.partitions, ef_union_of_dominates (↑group)
    h.allocation.toPartitions h.allocation.fair h.dominates extra.partitions.share_subset
    extra.outside extra.fair⟩

end Main.Separation

private theorem partitions_union {s t : Set UnitI} (dis : Disjoint s t)
    (left : Partitions B ∅ s) (right : Partitions C ∅ t) :
    Partitions (Allocation.union B C) ∅ (s ∪ t) := by
  have part : Partitions B t (s ∪ t) := by
    simpa only [union_empty, union_comm t s] using left.union_residue_left dis.symm
  exact part.union right

variable [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]

public theorem Extraction.Attempt.SplitSpec.complete
    (h : Attempt.SplitSpec a p A group strip rest)
    (left : GroupDivision a group (carrier strip.components) B)
    (right : GroupDivision a groupᶜ (carrier rest.components) C) :
    FairPartition a.valFuns (Allocation.union A (Allocation.union B C)) ∅
      (carrier p.components) := by
  have inside i (hi : i ∈ group) : (Allocation.union B C).alloc i = B.alloc i := by
    simp [right.outside i (by simpa using hi)]
  have outside i (hi : i ∉ group) : (Allocation.union B C).alloc i = C.alloc i := by
    simp [left.outside i hi]
  refine FairPartition.union ⟨h.partition, h.envyFree⟩
    ⟨partitions_union h.disjoint left.partitions right.partitions, ?_⟩
  apply h.toSeparated.ef_of_group_divisions h.strip_valid h.rest_valid
  · exact left.cover.trans (iUnion_congr fun i ↦ iUnion_congr fun hi ↦ (inside i hi).symm)
  · exact right.cover.trans (iUnion_congr fun i ↦ iUnion_congr fun hi ↦
      (outside i (Finset.mem_compl.mp hi)).symm)
  intro i j same
  by_cases hi : i ∈ group
  · have hj := same.mp hi
    simp only [EFAgents, inside i hi, inside j hj]
    exact left.fair i hi j hj
  · have hj := mt same.mpr hi
    simp only [EFAgents, outside i hi, outside j hj]
    exact right.fair i (Finset.mem_compl.mpr hi) j (Finset.mem_compl.mpr hj)

namespace Main

private theorem finish_spec [NeZero n] [∀ i, NullSingletonClass ((source.valFuns i).val :
    Measure UnitI)] {embed : Fin n ↪ α} (hn : 2 < n) {divideGroup : Share n α}
    (correct : divideGroup.Correct (restrict source embed) source)
    (valid : p.Valid (restrict source embed)) :
    FairPartition (restrict source embed).valFuns Value[source, tape, finish embed divideGroup p] ∅
      (carrier p.components) := by
  obtain ⟨out, exec, spec⟩ := Separation.run_embed_spec (tape := tape) embed hn correct valid
  rw [finish, Replay.eval_bind, exec]
  cases out with
  | dominated group d =>
    change Separation.DominatedDivision _ _ _ _ at spec
    simp only [Replay.eval_bind, Replay.eval_pure]
    exact spec.complete (correct.divide_group spec.nonempty spec.proper spec.valid)
  | split A group strip rest =>
    change Attempt.SplitSpec _ _ _ _ _ _ at spec
    have proper : group ≠ Finset.univ := by
      simpa using (Finset.compl_ne_univ_iff_nonempty _).mpr spec.compl_nonempty
    have other := (Finset.compl_ne_univ_iff_nonempty _).mpr spec.members_nonempty
    simp only [Replay.eval_bind, Replay.eval_pure]
    exact spec.complete (correct.divide_group spec.members_nonempty proper spec.strip_valid)
      (correct.divide_group spec.compl_nonempty other spec.rest_valid)

end Main
end EnvyFreeCake
