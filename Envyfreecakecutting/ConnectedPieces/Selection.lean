/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Program
import all Envyfreecakecutting.ConnectedPieces.Program

/-!
# Which cake belongs to a candidate

A successful cut record gives exactly the requested number of pieces. Each lies within one
free gap and takes a connected interval from it. The selected and unused pieces together
account for every point of the incoming gaps.
-/

namespace EnvyFreeCake.ConnectedPieces.Selection

open Algolean.Algorithms Residue Set

variable {gs : List (List Component)} {k : ℕ}

@[simp] public theorem length_pieces (s : Selection gs k) : s.pieces.length = k := by
  induction s with
  | done => rfl
  | skip _ _ ih => exact ih
  | take _ _ ih => simp [pieces, ih]

/-- Index the candidates by their SubCore labels. -/
public def piece {gs k} (s : Selection gs k) (label : Fin k) : List Component :=
  s.pieces[label.val]'(s.length_pieces.symm ▸ label.isLt)

@[simp] public theorem piece_mem (s : Selection gs k) (label : Fin k) : s.piece label ∈ s.pieces :=
  List.getElem_mem ..

public theorem piece_subset_gap (s : Selection gs k) {p} (hp : p ∈ s.pieces) :
    ∃ g ∈ gs, carrier p ⊆ carrier g := by
  induction s with
  | done => simp [pieces] at hp
  | skip g _ ih =>
    obtain ⟨d, hd, sub⟩ := ih hp
    exact ⟨d, List.mem_cons_of_mem _ hd, sub⟩
  | take cut _ ih =>
    obtain rfl | hm := List.mem_cons.mp hp
    · exact ⟨_, List.mem_cons_self, cut.carrier_prefix_subset⟩
    obtain ⟨d, hd, sub⟩ := ih hm
    obtain rfl | hd := List.mem_cons.mp hd
    · exact ⟨_, List.mem_cons_self, sub.trans cut.carrier_suffix_subset⟩
    · exact ⟨d, List.mem_cons_of_mem _ hd, sub⟩

/-- Every input point occurs in the selected or the unused cake. -/
public theorem covers (s : Selection gs k) :
    carrier s.pieces.flatten ∪ carrier s.unused.flatten = carrier gs.flatten := by
  induction s with
  | done => simp [pieces, unused]
  | skip g _ ih => simp [pieces, unused, carrier_append, ← ih, union_left_comm]
  | take cut tail ih =>
    simp only [pieces, unused, List.flatten_cons, carrier_append, union_assoc, ih]
    simp [← union_assoc]

private theorem disjoint_flatten {u : Set UnitI} {gaps : List (List Component)}
    (h : ∀ g ∈ gaps, Disjoint u (carrier g)) : Disjoint u (carrier gaps.flatten) := by
  induction gaps with
  | nil => simp
  | cons g gaps ih =>
    simp only [List.flatten_cons, carrier_append, disjoint_union_right]
    exact ⟨h g List.mem_cons_self, ih (List.forall_mem_cons.mp h).2⟩

/-- Leftover points, including cut endpoints, occur in none of the candidates. -/
public theorem disjoint_unused (s : Selection gs k) (ord : ∀ g ∈ gs, Ordered g)
    (sep : gs.Pairwise fun g d ↦ Disjoint (carrier g) (carrier d)) :
    Disjoint (carrier s.pieces.flatten) (carrier s.unused.flatten) := by
  induction s with
  | done => simp [pieces]
  | skip g tail ih =>
    have sub := subset_union_left (s := carrier tail.pieces.flatten) (t :=
        carrier tail.unused.flatten)
    rw [tail.covers] at sub
    simp only [pieces, unused, List.flatten_cons, carrier_append, disjoint_union_right]
    exact ⟨(disjoint_flatten (List.pairwise_cons.mp sep).1).symm.mono_left sub,
      ih (List.forall_mem_cons.mp ord).2 sep.tail⟩
  | take cut tail ih =>
    obtain ⟨ho, rest⟩ := List.forall_mem_cons.mp ord
    obtain ⟨hd, sep⟩ := List.pairwise_cons.mp sep
    have sub := subset_union_right (s := carrier tail.pieces.flatten) (t :=
        carrier tail.unused.flatten)
    rw [tail.covers] at sub
    have pre := (disjoint_flatten hd).mono_left cut.carrier_prefix_subset
    simp only [pieces, unused, List.flatten_cons, carrier_append, disjoint_union_left]
    refine ⟨Disjoint.mono_right sub ?_, ih (List.forall_mem_cons.mpr ⟨cut.ordered_suffix ho, rest⟩)
      (List.pairwise_cons.mpr ⟨fun d hm ↦ (hd d hm).mono_left cut.carrier_suffix_subset, sep⟩)⟩
    simpa only [List.flatten_cons, carrier_append, disjoint_union_right] using
      And.intro (cut.disjoint_prefix_suffix ho) pre

public theorem pieces_spec (s : Selection gs k)
    (ok : ∀ g ∈ gs, Ordered g ∧ OrdConnected (carrier g))
    (sep : gs.Pairwise fun g d ↦ Disjoint (carrier g) (carrier d)) :
    (∀ p ∈ s.pieces, Ordered p ∧ OrdConnected (carrier p)) ∧
      s.pieces.Pairwise (fun p q ↦ Disjoint (carrier p) (carrier q)) := by
  induction s with
  | done => simp [pieces]
  | skip _ _ ih => exact ih (fun g hg ↦ ok g (List.mem_cons_of_mem _ hg)) sep.tail
  | @take g gs k cut tail ih =>
    obtain ⟨ord, conn⟩ := ok g List.mem_cons_self
    have parts := Holdings.ordConnected_cut cut ord conn
    obtain ⟨head, rest⟩ := List.pairwise_cons.mp sep
    obtain ⟨all, dis⟩ := ih (List.forall_mem_cons.mpr ⟨⟨cut.ordered_suffix ord, parts.2⟩,
      (List.forall_mem_cons.mp ok).2⟩) (List.pairwise_cons.mpr
        ⟨fun d hd ↦ (head d hd).mono_left cut.carrier_suffix_subset, rest⟩)
    refine ⟨List.forall_mem_cons.mpr ⟨⟨cut.ordered_prefix ord, parts.1⟩, all⟩,
      List.pairwise_cons.mpr ⟨?_, dis⟩⟩
    intro p hp
    obtain ⟨d, hd, sub⟩ := tail.piece_subset_gap hp
    obtain rfl | hd := List.mem_cons.mp hd
    · exact (cut.disjoint_prefix_suffix ord).mono_right sub
    · exact (head d hd).mono cut.carrier_prefix_subset sub

end EnvyFreeCake.ConnectedPieces.Selection
