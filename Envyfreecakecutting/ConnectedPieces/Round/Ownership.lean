/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Round.Program
import all Envyfreecakecutting.ConnectedPieces.Round.Program
import all Envyfreecakecutting.ConnectedPieces.Round.Layout
import all Envyfreecakecutting.ConnectedPieces.Round.Decision

/-!
# Accounting for the holders after a round

Each new offer has a unique owner. When that agent accepts, the old holding becomes free.
Thus the entries in the rebuilt layout contain exactly one piece for each current holder,
even when the agents occur in a different order along the cake.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms Residue

variable {n : ℕ}

private def claims (is : List (Fin n)) (held : Fin n → Option (List Component)) :=
  is.filterMap fun i ↦ (held i).map (i, ·)

/-- The ordered layout and the per-agent holdings describe the same owners and pieces. -/
public def State.Accounted (b : State n) : Prop := b.layout.entries.Perm
    (claims (List.finRange n) b.held)

private theorem claims_mem {is : List (Fin n)} {held : Fin n → Option (List Component)} {i p} :
    (i,p) ∈ claims is held ↔ i ∈ is ∧ held i = some p := by
  simp [claims]

public theorem State.Accounted.mem {b : State n} (h : b.Accounted) {i p} :
    (i,p) ∈ b.layout.entries ↔ b.held i = some p := by
  rw [h.mem_iff, claims_mem]
  simp

public theorem State.Accounted.room {b : State n} (h : b.Accounted) (agent : Fin n)
    (free : b.held agent = none) :
    b.layout.entries.length < n := by
  have erase (is : List (Fin n)) : claims (is.erase agent) b.held = claims is b.held := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      by_cases eq : i = agent
      · simp [eq, claims, free]
      · cases e : b.held i <;> simp_all [claims]
  have hn := agent.isLt
  rw [h.length_eq, ← erase]
  apply (List.length_filterMap_le ..).trans_lt
  rw [List.length_erase_of_mem (List.mem_finRange agent), List.length_finRange]
  omega

namespace Round

private theorem owner_label {r : Core.Result n} (agent : Fin n)
    (inj : Function.Injective fun i ↦ (r.award i).label)
    (i : Fin n) : owner agent r (r.award i).label = i := by
  cases h : (List.finRange n).find? (fun j ↦ decide ((r.award j).label = (r.award i).label)) with
  | none => have := List.find?_eq_none.mp h i (List.mem_finRange i); simp at this
  | some j =>
    have eq : j = i := inj (show (r.award j).label =
        (r.award i).label by simpa using List.find?_some h)
    simpa [owner, h] using eq

private theorem boundary_parts (b : Layout (Fin n)) (take : Fin n → Bool) :
    (b.boundaries take).length = b.gaps.length ∧
    (b.boundaries take).flatten.filterMap Layout.ownerEntry = b.entries.filter (fun x ↦
      !(take x.1)) := by
  induction b with
  | free => exact ⟨rfl,rfl⟩
  | hold g i p rest ih =>
    cases e : take i <;> simp [List.filterMap_cons, Layout.boundaries, Layout.ownerEntry,
      Layout.entries, Layout.gaps, e, ih.1, ih.2]

private theorem split_claims (is : List (Fin n)) (old : Fin n → Option (List Component))
    (offer : Fin n → List Component) (take : Fin n → Bool) :
    ((is.filterMap (fun i ↦ if take i then some (i,offer i) else none)) ++
      (claims is old).filter (fun x ↦ !(take x.1))).Perm (claims is (update take old offer)) := by
  induction is with
  | nil => exact .nil
  | cons i is ih =>
    cases e : take i <;> cases f : old i <;>
      simp only [claims, List.filterMap_cons, update, e, f, Option.map, Bool.false_eq_true,
        ↓reduceIte, List.filter_cons, Bool.not_false, Bool.not_true, List.cons_append] at *
    all_goals first | exact ih | exact ih.cons _ | exact (List.perm_middle ..).trans (ih.cons _)

private theorem rebuild_accounted {b : State n} (hb : b.Accounted) (agent : Fin n)
    (s : Selection b.layout.gaps n) (r : Core.Result n) (bij : Function.Bijective fun i ↦
      (r.award i).label)
    (take : Fin n → Bool) :
    (Layout.pack (s.render (blocks agent r take) (b.layout.boundaries take))).entries.Perm
      (claims (List.finRange n) (update take b.held (share r))) := by
  let owners := (List.finRange n).map (owner agent r)
  have inverse := owner_label agent bij.1
  have perm : owners.Perm (List.finRange n) := by
    apply List.perm_ext_iff_of_nodup _ (List.nodup_finRange n) |>.mpr
    · intro i
      simpa [owners] using (show ∃ j, owner agent r j = i from ⟨_, inverse i⟩)
    · apply (List.nodup_finRange n).map
      intro x y he
      obtain ⟨i,rfl⟩ := bij.2 x
      obtain ⟨j,rfl⟩ := bij.2 y
      exact congrArg (fun i ↦ (r.award i).label) (by simpa [inverse] using he : i = j)
  have tagged (is : List (Fin n)) :
      (is.flatMap (block r take)).filterMap Layout.ownerEntry =
        is.filterMap (fun i ↦ if take i then some (i,share r i) else none) := by
    induction is with
    | nil => rfl
    | cons i is ih => cases e : take i <;> simp [List.filterMap_cons, block,
      Layout.ownerEntry, e, ih]
  have count := boundary_parts b.layout take
  have h := (s.render_perm (blocks agent r take) _ (by simp [blocks]) count.1).filterMap
      Layout.ownerEntry
  rw [(Layout.pack_parts _).2]
  apply h.trans
  rw [List.filterMap_append, List.filterMap_append, count.2]
  have noneLeft (ps : List (List Component)) :
      (ps.map (fun p ↦ (none,p) : List Component → Slot (Fin n))).filterMap Layout.ownerEntry =
        [] := by
    simp [Layout.ownerEntry]
  rw [noneLeft, List.append_nil]
  have eq : (blocks agent r take).flatten =
      owners.flatMap (block r take) := by simp [blocks,owners,List.flatMap_def,
      List.map_map,Function.comp_def]
  rw [eq, tagged]
  exact ((perm.filterMap _).append (hb.filter _)).trans (split_claims _ _ _ _)

end Round
end EnvyFreeCake.ConnectedPieces
