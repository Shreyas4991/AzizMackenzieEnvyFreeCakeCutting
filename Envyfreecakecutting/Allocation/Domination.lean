/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Allocation

/-!
# Domination with respect to the residue

One agent dominates another when, in the first agent's valuation, their lead covers the
entire residue. If everyone outside a group dominates every group member, an envy-free
division of the residue within the group preserves envy-freeness for everyone.
-/

namespace EnvyFreeCake.Allocation

open Algolean.Algorithms MeasureTheory Set

variable {α X : Type} [MeasurableSpace X] {a : AllocInstance α X}
variable {agent other : α} {residue extra : Set X}

/-- Even awarding the entire residue to the other agent would leave the first agent content. -/
public def Dominates (a : AllocInstance α X) (agent other : α) (residue : Set X) : Prop :=
  let μ : Measure X := (a.valFuns agent).val
  μ.real (a.allocInst.alloc other) + μ.real residue ≤ μ.real (a.allocInst.alloc agent)

/-- Express domination as a comparison between the residue and the agent's lead. -/
public theorem dominates_iff : Dominates a agent other residue ↔
    let μ : Measure X := (a.valFuns agent).val
    μ.real residue ≤ μ.real (a.allocInst.alloc agent) - μ.real (a.allocInst.alloc other) := by
  simp only [Dominates, le_sub_iff_add_le', add_comm]

@[simp] public theorem dominates_empty_iff : Dominates a agent other ∅ ↔
    EFAgents a agent other := by
  cases a
  simp [Dominates]

/-- Domination persists when the residue shrinks. -/
public theorem Dominates.mono (h : Dominates a agent other residue) (sub : extra ⊆ residue) :
    Dominates a agent other extra :=
  dominates_iff.mpr ((measureReal_mono (μ :=
    ((a.valFuns agent).val : Measure X)) sub).trans (dominates_iff.mp h))

/-- A dominated agent may receive any part of the residue without causing envy. -/
public theorem Dominates.value_union_le (h : Dominates a agent other residue)
    (sub : extra ⊆ residue) :
    let μ : Measure X := (a.valFuns agent).val
    μ.real (a.allocInst.alloc other ∪ extra) ≤ μ.real (a.allocInst.alloc agent) :=
  (measureReal_union_le ..).trans (h.mono sub)

/-- Adding disjoint awards preserves domination whenever the first agent weakly prefers
their own new award. This lets a lead earned before a Core sweep cover its final residue. -/
public theorem Dominates.union_of_efAgents {A B : Alloc α X} {v : α → ValFunction X}
    (h : Dominates ⟨A, v⟩ agent other residue) (fair : EFAgents ⟨B, v⟩ agent other)
    (hi : Disjoint (A.alloc agent) (B.alloc agent)) (hj : Disjoint (A.alloc other)
      (B.alloc other)) :
    Dominates ⟨union A B, v⟩ agent other residue := by
  have old := dominates_iff.mp h
  have new := efAgents_iff_measureReal.mp fair
  apply dominates_iff.mpr
  dsimp only at old ⊢
  rw [alloc_union, alloc_union, measureReal_union hi (B.allocMeasurable agent),
    measureReal_union hj (B.allocMeasurable other)]
  linarith

/-- An envy-free division of the residue among a dominated group preserves envy-freeness
for the whole population. The division may leave some residue for a later round. -/
public theorem ef_union_of_dominates {A B : Alloc α X} {v : α → ValFunction X} {cake : Set X}
    (group : Set α) (part : Partitions A residue cake) (fair : EF ⟨A, v⟩)
    (dom : ∀ i ∉ group, ∀ j ∈ group, Dominates ⟨A, v⟩ i j residue)
    (inside : ∀ i, B.alloc i ⊆ residue) (outside : ∀ i ∉ group, B.alloc i = ∅)
    (groupFair : ∀ i ∈ group, ∀ j ∈ group, EFAgents ⟨B, v⟩ i j) :
    EF ⟨union A B, v⟩ := by
  intro i j
  have own := measureReal_mono (μ := ((v i).val : Measure X)) (subset_union_left (s :=
      A.alloc i) (t := B.alloc i))
  by_cases hj : j ∈ group
  · by_cases hi : i ∈ group
    · have sep k := (part.disjointResidue k).mono_right (inside k)
      exact efAgents_union (fair i j) (groupFair i hi j hj) (sep i) (sep j)
    · apply efAgents_iff_measureReal.mpr
      simpa only [alloc_union] using ((dom i hi j hj).value_union_le (inside j)).trans own
  · apply efAgents_iff_measureReal.mpr
    simpa only [alloc_union, outside j hj, union_empty] using
      (efAgents_iff_measureReal.mp (fair i j)).trans own

end EnvyFreeCake.Allocation
