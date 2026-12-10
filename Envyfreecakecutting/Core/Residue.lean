/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Core.Program
public import Envyfreecakecutting.SubCore.Recursive.Round
public import Envyfreecakecutting.EqualPieces.Verification
import all Envyfreecakecutting.Residue.Basic
import all Envyfreecakecutting.Core.Program
import all Envyfreecakecutting.SubCore.Recursive.History
import all Envyfreecakecutting.SubCore.Recursive.Gaps
import all Envyfreecakecutting.SubCore.Recursive.SuffixValue

/-!
# The cake left after Core

Each award takes the intervals to the right of a recorded boundary. All intervals to its left
go back into the residue. When the awards use each label once, these prefixes and suffixes
partition the incoming cake. Sorting the prefixes puts the leftover intervals back into the
physical order required for the next call.
-/

namespace EnvyFreeCake.Core

open Algolean.Algorithms Residue SubCore.Recursive Set

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI} {r : Result n} {cs : List Component}

private theorem component_subset {c : Component} {ds : List Component} (hc : c ∈ ds) :
    c.carrier ⊆ carrier ds := fun _ hx ↦ mem_carrier_iff.mpr ⟨c,hc,hx⟩

private theorem mem_residue {c : Component} :
    c ∈ r.residue ↔ ∃ i, ∃ g ∈ r.history.gaps (r.award i).label,
      g.left < (r.award i).position ∧ c ∈ g.components := by
  simp [Result.residue,trimmings,List.mem_flatMap,and_assoc]

private theorem mem_share {i : Fin n} {x : UnitI} :
    x ∈ r.allocation.alloc i ↔ ∃ g ∈ r.history.gaps (r.award i).label,
      (r.award i).position ≤ g.left ∧ x ∈ carrier g.components := by
  simp [Result.allocation,History.suffix,mem_carrier_iff,List.mem_flatMap]
  grind

/-- The leftover components have the correct stored values for every agent. -/
public theorem Result.cacheCorrect_residue
    (phys : r.history.Physical a Finset.univ r.pieces) (i : Fin n) :
    CacheCorrect (a.valFuns i) (r.history.cache i) r.residue := by
  apply cacheCorrect_iff.mpr
  intro c hc
  obtain ⟨j,g,hg,_,hc⟩ := mem_residue.mp hc
  exact cacheCorrect_iff.mp (phys.cacheCorrect _ g hg i (Finset.mem_univ _)) c hc

variable (valid : r.history.Valid a Finset.univ r.pieces)
    (part : EqualPieces.IsPartition cs r.pieces)
variable (inj : Function.Injective fun i ↦ (r.award i).label)

include valid part inj

public theorem Result.ordered_residue : Ordered r.residue := by
  apply ordered_mergeSort
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro g hg
      exact (ordered_iff_pairwise.mp (valid.physical.ordered _ g (List.mem_of_mem_filter hg))).imp
        (fun h ↦ h.disjoint)
    · apply ((valid.disjoint _).filter _).imp
      intro g d hd c hc e he
      exact hd.mono (component_subset hc) (component_subset he)
  · apply (List.nodup_finRange n).imp
    intro i j h c hc d hd
    obtain ⟨g,hg,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨k,hk,hd⟩ := List.mem_flatMap.mp hd
    exact (part.disjoint (inj.ne h)).mono
      ((component_subset hc).trans (valid.physical.subset _ _ (List.mem_of_mem_filter hg)))
      ((component_subset hd).trans (valid.physical.subset _ _ (List.mem_of_mem_filter hk)))

public theorem Result.disjoint_shares : Pairwise fun i j ↦ Disjoint (r.allocation.alloc i)
    (r.allocation.alloc j) :=
  fun i j h ↦ (part.disjoint (inj.ne h)).mono (valid.physical.suffix_subset (r.award i))
    (valid.physical.suffix_subset (r.award j))

public theorem Result.disjoint_residue (i : Fin n) : Disjoint (r.allocation.alloc i)
    (carrier r.residue) := by
  apply Set.disjoint_left.mpr
  intro x hx hr
  obtain ⟨g,hg,hs,hx⟩ := mem_share.mp hx
  obtain ⟨c,hc,hy⟩ := mem_carrier_iff.mp hr
  obtain ⟨j,d,hd,lt,hc⟩ := mem_residue.mp hc
  have hy' := component_subset hc hy
  by_cases same : i = j
  · subst j
    have symm : Std.Symm (fun g d : Gap ↦ Disjoint (carrier g.components) (carrier d.components)) :=
      ⟨fun _ _ h ↦ h.symm⟩
    exact Set.disjoint_left.mp ((valid.disjoint _).forall hg hd
      (fun he ↦ (he ▸ hs).not_gt lt)) hx hy'
  · exact Set.disjoint_left.mp (part.disjoint (inj.ne same))
      (valid.physical.subset _ _ hg hx) (valid.physical.subset _ _ hd hy')

omit valid part inj

/-- If every label is awarded, each point of the input goes to an agent or to the residue. -/
public theorem Result.covers (part : EqualPieces.IsPartition cs r.pieces)
    (all : ∀ l, carrier ((r.history.gaps l).flatMap Gap.components) = carrier (r.pieces l))
    (onto : Function.Surjective fun i ↦ (r.award i).label) :
    (⋃ i, r.allocation.alloc i) ∪ carrier r.residue = carrier cs := by
  rw [← part.covers]
  ext x
  constructor
  · rintro (hx | hx)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨g,hg,_,hx⟩ := mem_share.mp hi
      obtain ⟨c,hc,hx⟩ := mem_carrier_iff.mp hx
      exact mem_iUnion.mpr ⟨_,all _ ▸ mem_carrier_iff.mpr ⟨c,List.mem_flatMap.mpr ⟨g,hg,hc⟩,hx⟩⟩
    · obtain ⟨c,hc,hx⟩ := mem_carrier_iff.mp hx
      obtain ⟨i,g,hg,_,hc⟩ := mem_residue.mp hc
      exact mem_iUnion.mpr ⟨_,all _ ▸ mem_carrier_iff.mpr ⟨c,List.mem_flatMap.mpr ⟨g,hg,hc⟩,hx⟩⟩
  · intro hx
    obtain ⟨l,hx⟩ := mem_iUnion.mp hx
    obtain ⟨i,rfl⟩ := onto l
    rw [← all] at hx
    obtain ⟨c,hc,hx⟩ := mem_carrier_iff.mp hx
    obtain ⟨g,hg,hc⟩ := List.mem_flatMap.mp hc
    rcases lt_or_ge g.left (r.award i).position with h | h
    · exact Or.inr (mem_carrier_iff.mpr ⟨c,mem_residue.mpr ⟨i,g,hg,h,hc⟩,hx⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨i,mem_share.mpr ⟨g,hg,h,mem_carrier_iff.mpr ⟨c,hc,hx⟩⟩⟩)

end EnvyFreeCake.Core
