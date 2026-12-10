/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Loop.Program
public import Envyfreecakecutting.ConnectedPieces.Round.Verification
import all Envyfreecakecutting.ConnectedPieces.Loop.Program
import all Envyfreecakecutting.ConnectedPieces.Round.Layout

/-!
# Reading the final allocation

The layout lists holdings and free gaps from left to right. When every agent holds a piece,
these entries give disjoint shares and account for the whole interval together with the residue.
The comparisons verified for the holders give envy-freeness in the original valuations.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms MeasureTheory Residue Set

variable {n : ℕ}

/-- The final shares are disjoint, connected and envy-free. Each is worth at least one third
of its owner's proportional share of the whole cake. -/
public structure IsAllocation (a : AllocInstance (Fin n) UnitI) (r : Result n) : Prop
    extends Allocation.Partitions r.allocation (carrier r.residue) univ where
  ordered : Ordered r.residue
  envyFree : EF ⟨r.allocation, a.valFuns⟩
  connected : ∀ i, IsConnected (r.allocation.alloc i)
  shareValue : ∀ i, ((a.valFuns i).val : Measure UnitI).real univ / (3 * n) ≤
    ((a.valFuns i).val : Measure UnitI).real (r.allocation.alloc i)

/-- Reading only the free gaps omits the held cells and preserves physical order. -/
public theorem Layout.gaps_sublist_cells {α : Type}
    (b : Layout α) : b.gaps.flatten.Sublist b.cells := by
  induction b with
  | free => simp [Layout.gaps, Layout.cells]
  | hold g i p rest ih => exact (ih.trans (List.sublist_append_right p _)).append_left g

private theorem Layout.entry_subset {α : Type} (b : Layout α) {x} (hx : x ∈ b.entries) :
    carrier x.2 ⊆ carrier b.cells := by
  induction b with
  | free => simp [Layout.entries] at hx
  | hold g i p rest ih =>
    rw [Layout.cells, carrier_append, carrier_append]
    obtain rfl | hm := List.mem_cons.mp hx
    · exact subset_union_left.trans subset_union_right
    · exact (ih hm).trans (subset_union_right.trans subset_union_right)

/-- Distinct entries of an ordered layout occupy disjoint parts of the cake. -/
public theorem Layout.disjoint_entries {α : Type} (b : Layout α) (ho : Ordered b.cells) :
    b.entries.Pairwise (fun p q ↦ Disjoint (carrier p.2) (carrier q.2)) := by
  induction b with
  | free => simp [Layout.entries]
  | hold g i p rest ih =>
    obtain ⟨_, ord, before⟩ := ordered_append_iff.mp (ordered_append_iff.mp ho).2.1
    exact List.pairwise_cons.mpr ⟨fun x hx ↦
      before.disjoint.mono_right (rest.entry_subset hx), ih ord⟩

private theorem finish_spec {a : AllocInstance (Fin n) UnitI} {totals : Fin n → ℝ} {b : State n}
    (valid : b.Valid (effectiveProfile a totals) (effectiveTotal ∘ totals))
    (recorded : ∀ i, totals i = ((a.valFuns i).val : Measure UnitI).real univ)
    (held : ∀ i, (b.held i).isSome) : IsAllocation a (finish b) := by
  let piece i := (b.held i).getD []
  have owns i : b.held i = some (piece i) := by
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (held i)
    simp [piece,hp]
  have entry i := valid.accounted.mem.mpr (owns i)
  have union : (⋃ i, carrier (piece i)) = carrier b.layout.holdings.held.flatten := by
    rw [b.layout.holdings_parts.2]
    ext x
    simp only [mem_iUnion, mem_carrier_iff, List.mem_flatten, List.mem_map, Prod.exists]
    constructor
    · rintro ⟨i,c,hc,hx⟩
      exact ⟨c, ⟨_, ⟨i, _, entry i, rfl⟩, hc⟩, hx⟩
    · rintro ⟨c, ⟨p, ⟨i, q, hq, rfl⟩, hc⟩, hx⟩
      have eq := Option.some.inj ((owns i).symm.trans (valid.accounted.mem.mp hq))
      exact ⟨i,c, eq ▸ hc,hx⟩
  have fair := valid.fair_original recorded
  have ordered :=
      ordered_iff_pairwise.mpr ((ordered_iff_pairwise.mp valid.ordered).sublist
      b.layout.gaps_sublist_cells)
  refine ⟨⟨?_, ?_, ?_⟩, ordered, Allocation.ef_iff_measureReal.mpr (fun i j ↦
    fair.le_own (owns i) (owns j)),
    fun i ↦ valid.connected i _ (owns i), fun i ↦ recorded i ▸ fair.meets i _ (owns i)⟩
  · intro i j hij
    have symm : Std.Symm (fun p q : Fin n × List Component ↦
        Disjoint (carrier p.2) (carrier q.2)) :=
      ⟨fun _ _ h ↦ h.symm⟩
    exact (b.layout.disjoint_entries valid.ordered).forall (entry i) (entry j) (fun h ↦
      hij (congrArg Prod.fst h))
  · intro i
    have sep := (b.layout.holdings.disjoint_held valid.ordered).symm
    rw [← union, b.layout.holdings_parts.1] at sep
    exact sep.mono_left (subset_iUnion _ i)
  · change (⋃ i, carrier (piece i)) ∪ carrier b.layout.gaps.flatten = univ
    rw [union, ← b.layout.holdings_parts.1, union_comm, b.layout.holdings.covers, valid.covers]

end EnvyFreeCake.ConnectedPieces
