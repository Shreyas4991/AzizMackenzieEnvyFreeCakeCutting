/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Residue.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# The gaps between held intervals

Read the cake from left to right. Before each held interval there is a free gap, and after the
last interval there is one more gap. A gap may be empty or consist of many cached cells.
Recording two prefix cuts per holder describes these gaps without changing endpoint ownership.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms Residue Set

/-- Cut off the free gap before a holder and then their award. The remaining holders lie
in the suffix. With no holders, the entire input is free. -/
public inductive Holdings : List Component → Type where
  | free (cs : List Component) : Holdings cs
  | hold {cs : List Component} (gap : PrefixCut cs) (award : PrefixCut gap.suffix)
      (rest : Holdings award.suffix) : Holdings cs

namespace Holdings

variable {cs : List Component}

/-- Free gaps in physical order, including empty boundary gaps. -/
public def gaps {cs : List Component} (h : Holdings cs) : List (List Component) :=
  match h with
  | .free ds => [ds]
  | .hold gap _ rest => gap.prefix :: rest.gaps

/-- The held intervals in the same order. -/
public def held {cs : List Component} (h : Holdings cs) : List (List Component) :=
  match h with
  | .free _ => []
  | .hold _ award rest => award.prefix :: rest.held

@[simp] public theorem gaps_free (cs : List Component) : (free cs).gaps = [cs] := by rfl
@[simp] public theorem held_free (cs : List Component) : (free cs).held = [] := by rfl

@[simp] public theorem length_gaps (h : Holdings cs) : h.gaps.length = h.held.length + 1 := by
  induction h with
  | free => rfl
  | hold _ _ _ ih => simp [gaps, held, ih]

private theorem connected_parts {s t : Set UnitI} (hb : Before s t) (hc : OrdConnected (s ∪ t)) :
    OrdConnected s ∧ OrdConnected t := by
  have before := before_iff.mp hb
  constructor
  · refine ⟨fun _ hx _ hy z hz ↦ ?_⟩
    exact (hc.out (Or.inl hx) (Or.inl hy) hz).resolve_right (fun h ↦ (before _ hy _ h).not_ge hz.2)
  · refine ⟨fun _ hx _ hy z hz ↦ ?_⟩
    exact (hc.out (Or.inr hx) (Or.inr hy) hz).resolve_left (fun h ↦ (before _ h _ hx).not_ge hz.1)

/-- Cutting an interval into a prefix and suffix leaves both sides order-connected. -/
public theorem ordConnected_cut (cut : PrefixCut cs) (ho : Ordered cs)
    (hc : OrdConnected (carrier cs)) :
    OrdConnected (carrier cut.prefix) ∧ OrdConnected (carrier cut.suffix) :=
  connected_parts (cut.before_prefix_suffix ho) (cut.carrier_prefix_union_suffix ▸ hc)

public theorem gap_subset (h : Holdings cs) {g} (hg : g ∈ h.gaps) : carrier g ⊆ carrier cs := by
  induction h with
  | free => obtain rfl := List.mem_singleton.mp hg; rfl
  | hold gap award rest ih =>
    obtain rfl | hm := List.mem_cons.mp hg
    · exact gap.carrier_prefix_subset
    · exact (ih hm).trans (award.carrier_suffix_subset.trans gap.carrier_suffix_subset)

/-- The gaps are ordered, disjoint intervals, even when their cache contains extra cuts. -/
public theorem gaps_spec (h : Holdings cs) (ho : Ordered cs) (hc : OrdConnected (carrier cs)) :
    (∀ g ∈ h.gaps, Ordered g ∧ OrdConnected (carrier g)) ∧
    h.gaps.Pairwise (fun g d ↦ Disjoint (carrier g) (carrier d)) := by
  induction h with
  | free ds => simpa [gaps] using And.intro ho hc
  | hold gap award rest ih =>
    have cut := ordConnected_cut gap ho hc
    obtain ⟨ok, sep⟩ := ih (award.ordered_suffix (gap.ordered_suffix ho))
      (ordConnected_cut award (gap.ordered_suffix ho) cut.2).2
    exact ⟨List.forall_mem_cons.mpr ⟨⟨gap.ordered_prefix ho, cut.1⟩, ok⟩, List.pairwise_cons.mpr
      ⟨fun g hg ↦ (gap.disjoint_prefix_suffix ho).mono_right
        ((rest.gap_subset hg).trans award.carrier_suffix_subset), sep⟩⟩

/-- The gap and award lists together cover the original cake, including the endpoints. -/
public theorem covers (h : Holdings cs) :
    carrier h.gaps.flatten ∪ carrier h.held.flatten = carrier cs := by
  induction h with
  | free => simp [gaps, held]
  | hold gap award rest ih =>
    simp only [gaps, held, List.flatten_cons, carrier_append]
    rw [union_union_union_comm, ih, union_assoc,
      award.carrier_prefix_union_suffix, gap.carrier_prefix_union_suffix]

public theorem disjoint_held (h : Holdings cs) (ho : Ordered cs) :
    Disjoint (carrier h.gaps.flatten) (carrier h.held.flatten) := by
  induction h with
  | free => simp [gaps, held]
  | hold gap award rest ih =>
    have gapSep := gap.disjoint_prefix_suffix ho
    have awardSep := award.disjoint_prefix_suffix (gap.ordered_suffix ho)
    have freeSub : carrier rest.gaps.flatten ⊆ carrier award.suffix :=
        rest.covers ▸ subset_union_left
    have heldSub : carrier rest.held.flatten ⊆ carrier award.suffix :=
        rest.covers ▸ subset_union_right
    simp only [gaps, held, List.flatten_cons, carrier_append, disjoint_union_left,
      disjoint_union_right]
    exact ⟨⟨gapSep.mono_right award.carrier_prefix_subset,
      awardSep.symm.mono_left freeSub⟩,
      ⟨gapSep.mono_right (heldSub.trans award.carrier_suffix_subset),
        ih (award.ordered_suffix (gap.ordered_suffix ho))⟩⟩

/-- Every additive interval quantity is accounted for by the gaps and the held pieces. -/
public theorem sum_gaps_add_held (h : Holdings cs) (ho : Ordered cs) (mass : List Component → ℝ)
    (add : ∀ {ds} (cut : PrefixCut ds), Ordered ds → mass cut.prefix + mass cut.suffix = mass ds) :
    (h.gaps.map mass).sum + (h.held.map mass).sum = mass cs := by
  induction h with
  | free => simp [gaps, held]
  | hold gap award rest ih =>
    simp only [gaps, held, List.map_cons, List.sum_cons]
    linarith [ih (award.ordered_suffix (gap.ordered_suffix ho)), add gap ho,
      add award (gap.ordered_suffix ho)]

end Holdings
end EnvyFreeCake.ConnectedPieces
