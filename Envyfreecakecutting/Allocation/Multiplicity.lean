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

@[simp] public theorem hit_pos {x : X} {s : Set X} : 0 < hit x s ↔ x ∈ s := by
  by_cases h : x ∈ s <;> simp [hit, h]

@[simp] public theorem hit_le_one (x : X) (s : Set X) : hit x s ≤ 1 :=
  Set.indicator_le_self s (fun _ ↦ (1 : ℕ)) x

grind_pattern hit_le_one => hit x s

public theorem hit_union {x : X} {s t : Set X} (h : hit x s + hit x t ≤ 1) :
    hit x (s ∪ t) = hit x s + hit x t := by
  apply Set.indicator_union_of_notMem_inter (s := s) (t := t) (f := fun _ ↦ (1 : ℕ))
  rintro ⟨hs, ht⟩
  simp [hit, hs, ht] at h

public theorem disjoint_of_hits {s t : Set X} (h : ∀ x, hit x s + hit x t ≤ 1) :
    Disjoint s t := Set.disjoint_left.mpr fun x hs ht ↦ by simpa [hit, hs, ht] using h x

public theorem hit_union_of_disjoint {s t : Set X} (h : Disjoint s t) (x : X) :
    hit x (s ∪ t) = hit x s + hit x t :=
  congrFun (Set.indicator_union_of_disjoint h (fun _ ↦ (1 : ℕ))) x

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

@[simp] public theorem multiplicity_pos {A : Alloc α X} {x : X} :
    0 < multiplicity A x ↔ ∃ i, x ∈ A.alloc i := by
  simp [multiplicity_eq_card, Finset.card_pos, Finset.Nonempty]

/-- Counting every point once is equivalent to coverage and both disjointness conditions. -/
public theorem partitions_iff_multiplicity {A : Alloc α X} {rest cake : Set X} :
    Partitions A rest cake ↔ ∀ x, multiplicity A x + hit x rest = hit x cake := by
  classical
  constructor
  · intro h x
    rw [← h.covers, hit_union_of_disjoint (Set.disjoint_iUnion_left.mpr h.disjointResidue)]
    congr 1
    simpa only [Finset.mem_univ, Set.iUnion_true] using!
      (Finset.indicator_biUnion_apply Finset.univ A.alloc (f := fun _ ↦ (1 : ℕ))
        (fun _ _ _ _ ne ↦ h.disjoint ne) x).symm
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
      rw [← hit_pos (s := cake), ← h x]
      simp

end EnvyFreeCake.Allocation
