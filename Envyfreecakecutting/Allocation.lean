/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Basic

/-!
# Combining partial allocations

When a later round distributes some of the remaining cake, each agent keeps both shares.
Their values add, so envy-freeness in each round gives envy-freeness for the combined shares.
The same operation accounts for the points still left over.
-/

namespace EnvyFreeCake.Allocation

open Algolean.Algorithms MeasureTheory Set

variable {α X : Type} [MeasurableSpace X] {A B : Alloc α X}

/-- Give each agent the union of their two shares. -/
public def union (A B : Alloc α X) : Alloc α X where
  alloc i := A.alloc i ∪ B.alloc i
  allocMeasurable i := (A.allocMeasurable i).union (B.allocMeasurable i)

@[simp] public theorem alloc_union (i : α) : (union A B).alloc i = A.alloc i ∪ B.alloc i := by rfl

/-- An agent's shares from two disjoint awards have additive value in any finite measure. -/
public theorem measureReal_alloc_union (μ : Measure X) [IsFiniteMeasure μ] {i : α}
    (h : Disjoint (A.alloc i) (B.alloc i)) :
    μ.real ((union A B).alloc i) = μ.real (A.alloc i) + μ.real (B.alloc i) := by
  rw [alloc_union, measureReal_union h (B.allocMeasurable i)]

/-- Each point of the input lies in exactly one share or in the residue. -/
public structure Partitions (A : Alloc α X) (residue cake : Set X) : Prop where
  disjoint : Pairwise fun i j ↦ Disjoint (A.alloc i) (A.alloc j)
  disjointResidue : ∀ i, Disjoint (A.alloc i) residue
  covers : (⋃ i, A.alloc i) ∪ residue = cake

variable {cake residue rest : Set X}

public theorem Partitions.share_subset (h : Partitions A residue cake) (i : α) : A.alloc i ⊆ cake :=
  h.covers ▸ (subset_iUnion A.alloc i).trans subset_union_left

public theorem Partitions.residue_subset (h : Partitions A residue cake) : residue ⊆ cake :=
  h.covers ▸ subset_union_right

/-- Putting untouched cake back into the residue extends the partition to that cake. -/
public theorem Partitions.union_residue_left (h : Partitions A residue cake) {untouched : Set X}
    (dis : Disjoint untouched cake) : Partitions A (untouched ∪ residue) (untouched ∪ cake) :=
  ⟨h.disjoint, fun i ↦ disjoint_union_right.mpr
    ⟨(dis.mono_right (h.share_subset i)).symm, h.disjointResidue i⟩,
    by rw [union_left_comm, h.covers]⟩

public theorem Partitions.union (h : Partitions A residue cake) (h' : Partitions B rest residue) :
    Partitions (union A B) rest cake := by
  have cross i j := (h.disjointResidue i).mono_right (h'.share_subset j)
  constructor
  · intro i j hij
    exact disjoint_sup_left.mpr
      ⟨disjoint_sup_right.mpr ⟨h.disjoint hij, cross i j⟩,
       disjoint_sup_right.mpr ⟨(cross j i).symm, h'.disjoint hij⟩⟩
  · exact fun i ↦ disjoint_sup_left.mpr ⟨(h.disjointResidue i).mono_right h'.residue_subset,
      h'.disjointResidue i⟩
  · simp only [alloc_union, iUnion_union_distrib, union_assoc, h'.covers, h.covers]

variable {v : α → ValFunction X}

/-- Compare two shares using the first agent's real-valued measure. -/
public theorem efAgents_iff_measureReal {i j : α} : EFAgents ⟨A, v⟩ i j ↔
    ((v i).val : Measure X).real (A.alloc j) ≤ ((v i).val : Measure X).real (A.alloc i) := by
  simp only [FiniteMeasure.measureReal_eq_coe_coeFn, NNReal.coe_le_coe]

/-- Envy-freeness can be checked in the real-valued measures of the agents. -/
public theorem ef_iff_measureReal : EF ⟨A, v⟩ ↔ ∀ i j,
    ((v i).val : Measure X).real (A.alloc j) ≤ ((v i).val : Measure X).real (A.alloc i) :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ efAgents_iff_measureReal

/-- An agent who prefers their share in both rounds also prefers the union of their shares. -/
public theorem efAgents_union {i j : α} (hA : EFAgents ⟨A, v⟩ i j) (hB : EFAgents ⟨B, v⟩ i j)
    (hi : Disjoint (A.alloc i) (B.alloc i)) (hj : Disjoint (A.alloc j) (B.alloc j)) :
    EFAgents ⟨union A B, v⟩ i j := by
  apply efAgents_iff_measureReal.mpr
  rw [measureReal_alloc_union _ hj, measureReal_alloc_union _ hi]
  exact add_le_add (efAgents_iff_measureReal.mp hA) (efAgents_iff_measureReal.mp hB)

/-- Envy-freeness is preserved when the two shares of each agent are disjoint. -/
public theorem ef_union (hA : EF ⟨A, v⟩) (hB : EF ⟨B, v⟩)
    (hd : ∀ i, Disjoint (A.alloc i) (B.alloc i)) :
    EF ⟨union A B, v⟩ := fun i j ↦ efAgents_union (hA i j) (hB i j) (hd i) (hd j)

/-- The allocation before the first award. -/
public def empty (α X : Type) [MeasurableSpace X] : Alloc α X :=
  ⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty⟩

@[simp] public theorem alloc_empty (i : α) : (empty α X).alloc i = ∅ := by rfl

/-- An envy-free division of everything except the specified residue. -/
public structure FairPartition (v : α → ValFunction X) (A : Alloc α X) (residue cake : Set X) :
    Prop extends Partitions A residue cake where
  fair : EF ⟨A, v⟩

public theorem FairPartition.empty (v : α → ValFunction X) (cake : Set X) :
    FairPartition v (Allocation.empty α X) cake cake :=
  ⟨⟨by simp [Pairwise], by simp, by simp⟩, fun _ _ ↦ le_rfl⟩

public theorem FairPartition.union (h : FairPartition v A residue cake)
    (h' : FairPartition v B rest residue) : FairPartition v (union A B) rest cake :=
  ⟨h.toPartitions.union h'.toPartitions,
    ef_union h.fair h'.fair fun i ↦ (h.disjointResidue i).mono_right (h'.share_subset i)⟩

/-- Each agent values their share at least at the average value of the allocated cake. -/
public theorem average_le_of_ef [Fintype α] (h : EF ⟨A, v⟩) (agent : α) :
    ((v agent).val : Measure X).real (⋃ i, A.alloc i) / Fintype.card α ≤
      ((v agent).val : Measure X).real (A.alloc agent) := by
  let : Nonempty α := ⟨agent⟩
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := α))).mpr
  apply (measureReal_iUnion_fintype_le A.alloc).trans
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
    ef_iff_measureReal.mp h agent i)

/-- In a complete division among a group, an agent who prefers their own award receives
at least one nth of its value, where n is the total number of agents. -/
public theorem group_value_le_card_mul {n : ℕ} {a : AllocInstance (Fin n) X} {A : Alloc (Fin n) X}
    {cake : Set X} (members : Finset (Fin n))
    (cover : cake = ⋃ j ∈ members, A.alloc j) (i : Fin n)
    (fair : ∀ j ∈ members, EFAgents ⟨A, a.valFuns⟩ i j) :
    ((a.valFuns i).val : Measure X).real cake ≤
      n * ((a.valFuns i).val : Measure X).real (A.alloc i) := by
  let μ : Measure X := (a.valFuns i).val
  change μ.real cake ≤ n * μ.real (A.alloc i)
  rw [cover]
  calc
    _ ≤ ∑ j ∈ members, μ.real (A.alloc j) := measureReal_biUnion_finset_le ..
    _ ≤ ∑ _j ∈ members, μ.real (A.alloc i) := Finset.sum_le_sum fun j hj ↦
      efAgents_iff_measureReal.mp (fair j hj)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      gcongr
      simpa using members.card_le_univ

/-- If an agent prefers their award to every award in their group, and values their
group's cake at least n times as much as another group's cake, they do not envy any
member of that other group. -/
public theorem efAgents_of_group_preference {n : ℕ} {a : AllocInstance (Fin n) X}
    {A : Alloc (Fin n) X} {own other : Finset (Fin n)} {cake rest : Set X} {i j : Fin n}
    (own_cover : cake = ⋃ k ∈ own, A.alloc k) (other_cover : rest = ⋃ k ∈ other, A.alloc k)
    (hj : j ∈ other) (fair : ∀ k ∈ own, EFAgents ⟨A, a.valFuns⟩ i k)
    (pref : let μ : Measure X := (a.valFuns i).val; n * μ.real rest ≤ μ.real cake) :
    EFAgents ⟨A, a.valFuns⟩ i j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have sub : A.alloc j ⊆ rest := other_cover ▸ subset_iUnion₂_of_subset j hj Subset.rfl
  exact efAgents_iff_measureReal.mpr (le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_left (measureReal_mono sub) hn.le).trans
      (pref.trans (group_value_le_card_mul own own_cover i fair))) hn)

end EnvyFreeCake.Allocation
