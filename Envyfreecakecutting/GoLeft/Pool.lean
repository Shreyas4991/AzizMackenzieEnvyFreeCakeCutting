/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.GoLeft.Attachment
public import Envyfreecakecutting.Extraction.Partition
import all Envyfreecakecutting.GoLeft.Program

/-!
# Sharing the strips set aside at an attachment

The smaller group divides one strip from each of the rounds chosen for the pool.
The stored values of disjoint strips add up to the value of the cake actually divided.
An envy-free division of that cake supplies the advantage used in the attachment proof.
-/

namespace EnvyFreeCake.GoLeft

open Algolean.Algorithms MeasureTheory Extraction Residue Set

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI}

/-- The pool contains exactly the listed strips, with correct recorded values. -/
public theorem stripPool_spec (m : Move n) {xs : List (Snapshot n)} {cake : Set UnitI}
    (part : Partition a (xs.map (fun s ↦ s.pending m)) cake) :
    (stripPool m xs).Valid a ∧ carrier (stripPool m xs).components = cake := by
  induction xs generalizing cake with
  | nil =>
    cases part
    exact ⟨⟨by simp [stripPool, emptyPiece], by simp [stripPool, emptyPiece]⟩, by
      simp [stripPool, emptyPiece]⟩
  | cons s xs ih =>
    cases part with
    | cons valid tail dis =>
      obtain ⟨v, eq⟩ := ih tail
      refine ⟨valid.join v (eq ▸ dis), ?_⟩
      change carrier ((s.pending m).join (stripPool m xs)).components = _
      rw [Piece.carrier_join, eq]

/-- Pooling one pending strip per selected round consumes only pieces from the original
extraction. The result remains a valid input for the smaller call. -/
public theorem pool_partition (m : Move n) {xs rounds : List (Snapshot n)} {rest : Piece n}
    {cake : Set UnitI} (all : Partition a (rounds.flatMap Snapshot.extractedPieces ++ [rest]) cake)
    (chosen : xs.Subperm rounds) (pending : ∀ s ∈ xs, m.offered < (s.order m.owner).length) :
    let pool := stripPool m xs
    pool.Valid a ∧ Partition a (xs.map (·.pending m)) (carrier pool.components) := by
  have inside s (hs : s ∈ xs) : s.pending m ∈ s.extractedPieces := by
    have lt : m.offered < (s.strips m.owner).length := by simpa [Snapshot.order] using pending s hs
    apply List.mem_flatMap.mpr ⟨m.owner, List.mem_finRange _, ?_⟩
    simp only [Snapshot.pending, List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some]
    exact List.mem_map_of_mem (List.getElem_mem lt)
  have incl := List.Sublist.flatMap_right xs (fun s hs ↦ List.singleton_sublist.mpr (inside s hs))
  rw [← List.map_eq_flatMap] at incl
  obtain ⟨zs, perm, sub⟩ := List.subperm_iff.mp chosen
  have reorder := perm.flatMap (f := Snapshot.extractedPieces) (fun _ _ ↦ List.Perm.refl _)
  have sel := ((incl.trans (sub.flatMap Snapshot.extractedPieces)).subperm.trans reorder.subperm)
    |>.trans (List.sublist_append_left _ [rest]).subperm
  have selected := all.subperm sel
  obtain ⟨valid, cover⟩ := stripPool_spec m selected
  exact ⟨valid, cover ▸ selected⟩

public theorem value_stripPool [∀ i, NullSingletonClass ((a.valFuns i).val : Measure UnitI)]
    (m : Move n) {xs : List (Snapshot n)} {cake : Set UnitI}
    (part : Partition a (xs.map (fun s ↦ s.pending m)) cake) (agent : Fin n) :
    ((a.valFuns agent).val : Measure UnitI).real cake =
      (xs.map fun s ↦ (s.pending m).value agent).sum := by
  induction xs generalizing cake with
  | nil => cases part; simp
  | cons s xs ih =>
    cases part with
    | cons valid tail dis =>
      have measurable := (stripPool_spec m tail).2 ▸
        measurableSet_carrier (stripPool m xs).components
      rw [measureReal_union dis measurable, ih tail, ← valid.value_eq]
      rfl

/-- Only participants receive cake. Their shares cover the pool and each participant
weakly prefers their own share to every other participant's. -/
public structure GroupDivision (a : AllocInstance (Fin n) UnitI) (members : Finset (Fin n))
    (cake : Set UnitI) (A : Alloc (Fin n) UnitI) : Prop where
  partitions : Allocation.Partitions A ∅ cake
  outside : ∀ i ∉ members, A.alloc i = ∅
  fair : ∀ i ∈ members, ∀ j ∈ members, EFAgents ⟨A, a.valFuns⟩ i j

/-- The participating agents alone cover the entire input to their division. -/
public theorem GroupDivision.cover {members : Finset (Fin n)} {cake : Set UnitI}
    {A : Alloc (Fin n) UnitI} (h : GroupDivision a members cake A) :
    cake = ⋃ k ∈ members, A.alloc k := by
  rw [← h.partitions.covers, union_empty]
  apply subset_antisymm _ (iUnion₂_subset fun k _ ↦ subset_iUnion _ k)
  apply iUnion_subset
  intro k
  by_cases hk : k ∈ members
  · exact subset_iUnion₂_of_subset k hk Subset.rfl
  · simp [h.outside k hk]

/-- The actual gain from a subgroup division satisfies all four bounds for the pool. -/
public theorem GroupDivision.poolAdvantage {members : Finset (Fin n)} {cake : Set UnitI}
    {A : Alloc (Fin n) UnitI} (h : GroupDivision a members cake A) (i j : Fin n) :
    let μ : Measure UnitI := (a.valFuns i).val
    PoolAdvantage n (i ∈ members) (j ∈ members) (μ.real cake)
      (μ.real (A.alloc i) - μ.real (A.alloc j)) := by
  constructor
  · intro hi hj
    exact sub_nonneg.mpr (Allocation.efAgents_iff_measureReal.mp (h.fair i hi j hj))
  · intro hi hj
    simp [h.outside i hi, h.outside j hj]
  · intro hi hj
    simpa [h.outside j hj] using
      Allocation.group_value_le_card_mul members h.cover i (h.fair i hi)
  · intro hi _
    simpa [h.outside i hi] using (neg_le_neg
      (measureReal_mono (μ := ((a.valFuns i).val : Measure UnitI)) (h.partitions.share_subset j)))

end EnvyFreeCake.GoLeft
