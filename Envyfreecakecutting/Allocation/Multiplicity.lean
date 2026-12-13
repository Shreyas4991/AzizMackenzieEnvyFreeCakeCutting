/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Allocation

/-!
# Counting the shares that contain a point

In a physical partition each point of the cake occurs once, including endpoints and
points of zero value. Counting occurrences lets us regroup awards and strips without
having to choose an owner for any empty piece.
-/

namespace EnvyFreeCake.Allocation

open Algolean.Algorithms Set

variable {X : Type}

/-- The contribution of a single set to the number of occurrences of a point. -/
public noncomputable def hit (x : X) (s : Set X) : ℕ := by
  classical exact if x ∈ s then 1 else 0

@[simp] public theorem hit_empty (x : X) : hit x ∅ = 0 := by simp [hit]

public theorem hit_le_one (x : X) (s : Set X) : hit x s ≤ 1 := by
  unfold hit
  split <;> decide

public theorem hit_union {x : X} {s t : Set X} (h : hit x s + hit x t ≤ 1) :
    hit x (s ∪ t) = hit x s + hit x t := by
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp_all [hit]

public theorem disjoint_of_hits {s t : Set X} (h : ∀ x, hit x s + hit x t ≤ 1) :
    Disjoint s t := Set.disjoint_left.mpr fun x hs ht ↦ by simpa [hit, hs, ht] using h x

public theorem hit_union_of_disjoint {s t : Set X} (h : Disjoint s t) (x : X) :
    hit x (s ∪ t) = hit x s + hit x t := by
  apply hit_union
  by_cases hs : x ∈ s
  · simp [hit, hs, Set.disjoint_left.mp h hs]
  · simpa [hit, hs] using hit_le_one x t

variable {α : Type} [MeasurableSpace X] [Fintype α]

/-- Count how many agents' shares contain the point. -/
public noncomputable def multiplicity (A : Alloc α X) (x : X) : ℕ := ∑ i, hit x (A.alloc i)

@[simp] public theorem multiplicity_empty (x : X) : multiplicity (empty α X) x = 0 := by
  simp [multiplicity]

public theorem hit_share_le (A : Alloc α X) (i : α) (x : X) :
    hit x (A.alloc i) ≤ multiplicity A x :=
  Finset.single_le_sum (f := fun i ↦ hit x (A.alloc i))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)

public theorem multiplicity_union {A B : Alloc α X} {x : X}
    (h : multiplicity A x + multiplicity B x ≤ 1) :
    multiplicity (union A B) x = multiplicity A x + multiplicity B x := by
  unfold multiplicity
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [alloc_union]
  exact hit_union ((Nat.add_le_add (hit_share_le A i x) (hit_share_le B i x)).trans h)

private theorem multiplicity_eq_card (A : Alloc α X) (x : X) :
    multiplicity A x = (by classical exact (Finset.univ.filter fun i ↦ x ∈ A.alloc i).card) := by
  classical simp [multiplicity, hit, Finset.sum_boole]

/-- Counting every point once is equivalent to coverage and both disjointness conditions. -/
public theorem partitions_iff_multiplicity {A : Alloc α X} {rest cake : Set X} :
    Partitions A rest cake ↔ ∀ x, multiplicity A x + hit x rest = hit x cake := by
  classical
  constructor
  · intro h x
    rw [← h.covers, hit_union_of_disjoint (Set.disjoint_iUnion_left.mpr h.disjointResidue)]
    congr 1
    rw [multiplicity_eq_card]
    by_cases mem : ∃ i, x ∈ A.alloc i
    · obtain ⟨i, hi⟩ := mem
      have uniq : (Finset.univ.filter fun j ↦ x ∈ A.alloc j) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hj ↦ by_contra fun ne ↦ Set.disjoint_left.mp (h.disjoint ne) hj hi,
          fun eq ↦ eq ▸ hi⟩
      simp [uniq, hit, Set.mem_iUnion.mpr ⟨i, hi⟩]
    · simpa [hit, mem, Finset.filter_false_of_mem] using
        (Finset.filter_eq_empty_iff.mpr (fun i _ ↦ fun hi ↦ mem ⟨i, hi⟩) :
          (Finset.univ.filter fun i ↦ x ∈ A.alloc i) = ∅)
  · intro h
    have cap x := (h x).le.trans (hit_le_one x cake)
    constructor
    · intro i j ne
      apply Set.disjoint_left.mpr
      intro x hi hj
      have le : (Finset.univ.filter fun i ↦ x ∈ A.alloc i).card ≤ 1 := by
        rw [← multiplicity_eq_card]
        exact (Nat.le_add_right ..).trans (cap x)
      exact ne (Finset.card_le_one.mp le i (by simp [hi]) j (by simp [hj]))
    · exact fun i ↦ disjoint_of_hits fun x ↦
        (Nat.add_le_add_right (hit_share_le A i x) _).trans (cap x)
    · ext x
      have eq := h x
      rw [multiplicity_eq_card] at eq
      have pos : 0 < (Finset.univ.filter fun i ↦ x ∈ A.alloc i).card ↔ ∃ i, x ∈ A.alloc i := by
        simp [Finset.card_pos, Finset.Nonempty]
      simp only [Set.mem_union, Set.mem_iUnion]
      by_cases hr : x ∈ rest <;> by_cases hc : x ∈ cake <;> simp_all [hit]

end EnvyFreeCake.Allocation
