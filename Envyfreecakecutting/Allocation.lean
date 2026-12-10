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

public theorem Partitions.union (h : Partitions A residue cake) (h' : Partitions B rest residue) :
    Partitions (union A B) rest cake := by
  have cross i j := (h.disjointResidue i).mono_right (h'.share_subset j)
  constructor
  · intro i j hij
    exact disjoint_sup_left.mpr
      ⟨disjoint_sup_right.mpr ⟨h.disjoint hij, cross i j⟩,
       disjoint_sup_right.mpr ⟨(cross j i).symm, h'.disjoint hij⟩⟩
  · exact fun i ↦ disjoint_sup_left.mpr ⟨(h.disjointResidue i).mono_right h'.residue_subset, h'.disjointResidue i⟩
  · simp only [alloc_union, iUnion_union_distrib, union_assoc, h'.covers, h.covers]

variable {v : α → ValFunction X}

/-- Envy-freeness can be checked in the real-valued measures of the agents. -/
public theorem ef_iff_measureReal : EF ⟨A, v⟩ ↔ ∀ i j,
    ((v i).val : Measure X).real (A.alloc j) ≤ ((v i).val : Measure X).real (A.alloc i) := by
  simp only [FiniteMeasure.measureReal_eq_coe_coeFn, NNReal.coe_le_coe]

/-- Envy-freeness is preserved when the two shares of each agent are disjoint. -/
public theorem ef_union (hA : EF ⟨A, v⟩) (hB : EF ⟨B, v⟩) (hd : ∀ i, Disjoint (A.alloc i) (B.alloc i)) :
    EF ⟨union A B, v⟩ := by
  apply ef_iff_measureReal.mpr
  intro i j
  rw [alloc_union, alloc_union, measureReal_union (hd j) (B.allocMeasurable j),
    measureReal_union (hd i) (B.allocMeasurable i)]
  exact add_le_add (ef_iff_measureReal.mp hA i j) (ef_iff_measureReal.mp hB i j)

/-- Each agent values their share at least at the average value of the allocated cake. -/
public theorem average_le_of_ef [Fintype α] (h : EF ⟨A, v⟩) (agent : α) :
    ((v agent).val : Measure X).real (⋃ i, A.alloc i) / Fintype.card α ≤
      ((v agent).val : Measure X).real (A.alloc agent) := by
  let : Nonempty α := ⟨agent⟩
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := α))).mpr
  apply (measureReal_iUnion_fintype_le A.alloc).trans
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ ef_iff_measureReal.mp h agent i)

end EnvyFreeCake.Allocation
