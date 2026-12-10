/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Round.Ownership
public import Envyfreecakecutting.Core.Offers
public import Envyfreecakecutting.ConnectedPieces.Verification
import all Envyfreecakecutting.SubCore.Recursive.Cells
import all Envyfreecakecutting.ConnectedPieces.Round.Program
import all Envyfreecakecutting.ConnectedPieces.Round.Ownership
import all Envyfreecakecutting.ConnectedPieces.Round.Layout
import all Envyfreecakecutting.ConnectedPieces.Gaps
import all Envyfreecakecutting.ConnectedPieces.Selection
import all Envyfreecakecutting.Core.Program
import all Envyfreecakecutting.SubCore.Recursive.History
import Mathlib.Data.List.Forall2

/-!
# Where the accepted and returned pieces lie

On each label, the trimmings precede the offered suffix. Together they cover the candidate,
so an accepted offer is an interval. Replacing the candidates by these subdivisions keeps
every point of the cake in order and preserves the cached values on all remaining cells.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms MeasureTheory Residue SubCore.Recursive Set

/-- A property inherited by both sides of a concatenation holds on every gap and holding. -/
public theorem Layout.parts {α} (b : Layout α) {P : List Component → Prop} (hp : P b.cells)
    (apart : ∀ {xs ys}, P (xs ++ ys) → P xs ∧ P ys) :
    (∀ g ∈ b.gaps, P g) ∧ (∀ x ∈ b.entries, P x.2) := by
  induction b with
  | free => simpa [Layout.gaps, Layout.entries, Layout.cells] using hp
  | hold g i p rest ih =>
    obtain ⟨hg,ht⟩ := apart hp
    obtain ⟨hh,hr⟩ := apart ht
    obtain ⟨gs,ps⟩ := ih hr
    exact ⟨List.forall_mem_cons.mpr ⟨hg,gs⟩,List.forall_mem_cons.mpr ⟨hh,ps⟩⟩

namespace Round

variable {n : ℕ} {a : AllocInstance (Fin n) UnitI} {agent : Fin n} {b : State n}
variable {s : Selection b.layout.gaps n} {r : Core.Result n} {total : ℝ}
    {rows : Fin n → Component → ℝ}

private theorem split_cells (h : Core.IsOffer a agent rows s.piece r) (i : Fin n) :
    Core.trimmings r i ++ share r i =
      (r.history.gaps (r.award i).label).flatMap Gap.components := by
  rw [Core.trimmings, share, History.suffix, ← List.flatMap_append,
    (h.valid.keys _).before_append_after]

private theorem split_facts (h : Core.IsOffer a agent rows s.piece r) (i : Fin n) :
    Refines (s.piece (r.award i).label) (Core.trimmings r i ++ share r i) ∧
    ∀ j, CacheCorrect (a.valFuns j) (r.history.cache j) (Core.trimmings r i ++ share r i) := by
  rw [split_cells h i]
  refine ⟨⟨h.coversLabel _, fun _ ↦ h.cellsOrdered _⟩, fun j ↦ cacheCorrect_iff.mpr ?_⟩
  intro c hc
  obtain ⟨g,hg,hc⟩ := List.mem_flatMap.mp hc
  exact cacheCorrect_iff.mp (h.valid.physical.cacheCorrect _ g hg j (Finset.mem_univ _)) c hc

private theorem share_interval
    (prep : IsPreparation a agent (cs := b.layout.cells) total b.cache s rows)
    (h : Core.IsOffer a agent rows s.piece r) (i : Fin n) :
    Ordered (share r i) ∧ OrdConnected (carrier (share r i)) := by
  have f := (split_facts h i).1
  obtain ⟨_,ord,before⟩ := ordered_append_iff.mp (f.ordered (prep.ordered _ (s.piece_mem _)))
  refine ⟨ord, (Holdings.connected_parts before ?_).2⟩
  rw [← carrier_append, f.carrier_eq]
  exact (isPreconnected_iff_ordConnected (α := ↥unitInterval)).mp (prep.connected _
    (s.piece_mem _)).2

private theorem rebuild_geometry
    (prep : IsPreparation a agent (cs := b.layout.cells) total b.cache s rows)
    (h : Core.IsOffer a agent rows s.piece r) (take : Fin n → Bool)
    (cached : ∀ i, CacheCorrect (a.valFuns i) (b.cache i) b.layout.cells) :
    let layout := Layout.pack (s.render (blocks agent r take) (b.layout.boundaries take))
    Refines b.layout.cells layout.cells ∧
      ∀ i, CacheCorrect (a.valFuns i) (r.history.cache i) layout.cells := by
  have inverse l : (r.award (owner agent r l)).label = l := by
    obtain ⟨i,rfl⟩ := h.labels.2 l
    rw [owner_label agent h.labels.1]
  constructor
  · apply Layout.rebuild_refines
    apply List.forall₂_of_length_eq_of_get (by simp [blocks])
    intro j hj _
    let l : Fin n := ⟨j, by simpa using hj⟩
    have e := (split_facts h (owner agent r l)).1
    rw [inverse] at e
    simpa [blocks, block, l, Selection.piece, List.get_eq_getElem] using e
  · intro i
    rw [(Layout.pack_parts _).1]
    apply cacheCorrect_iff.mpr
    intro c hc
    obtain ⟨slot,hm,hc⟩ := List.mem_flatMap.mp hc
    have perm := s.render_perm (blocks agent r take) (b.layout.boundaries take) (by simp [blocks])
      (boundary_parts b.layout take).1
    rcases List.mem_append.mp (perm.mem_iff.mp hm) with hs | hu
    · rcases List.mem_append.mp hs with hb | he
      · obtain ⟨blk,hb,hm⟩ := List.mem_flatten.mp hb
        obtain ⟨l,_,rfl⟩ := List.mem_map.mp hb
        have both := cacheCorrect_append.mp ((split_facts h (owner agent r l)).2 i)
        rcases List.mem_cons.mp hm with rfl | hr
        · exact cacheCorrect_iff.mp both.1 _ hc
        · obtain rfl := List.mem_singleton.mp hr
          exact cacheCorrect_iff.mp both.2 _ hc
      · have edges (d : Layout (Fin n)) (x : Slot (Fin n)) (hx : x ∈ (d.boundaries take).flatten) :
            ∃ j, (j,x.2) ∈ d.entries := by
          induction d with
          | free => simp [Layout.boundaries] at hx
          | hold g j p rest ih =>
            obtain rfl | hrest := List.mem_cons.mp hx
            · exact ⟨_,List.mem_cons_self⟩
            obtain ⟨k,hk⟩ := ih hrest
            exact ⟨_,List.mem_cons_of_mem _ hk⟩
        obtain ⟨j,hj⟩ := edges _ _ he
        have old := (b.layout.parts (cached i) (fun h ↦ cacheCorrect_append.mp h)).2 _ hj
        exact cacheCorrect_iff.mp (h.preserves i _ (prep.preserves i _ old)) c hc
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
      exact cacheCorrect_iff.mp (h.preserves i _ (prep.cached i _
        (List.mem_append_right _ hg))) c hc

end Round
end EnvyFreeCake.ConnectedPieces
