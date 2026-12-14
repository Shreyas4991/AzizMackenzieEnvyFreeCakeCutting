/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Round.Layout
import all Envyfreecakecutting.ConnectedPieces.Round.Layout
import all Envyfreecakecutting.ConnectedPieces.Program

/-!
# Putting the cake back in physical order

The candidate cutter records which gap it visited at each cut. Replaying that record places
each subdivided candidate at its old position, with the old holders between the gaps.
Packing the resulting list joins the unclaimed cake on either side of a released holding.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms Residue

variable {α : Type}

private def interleave (gs : List (List Component))
    (edges : List (List (Slot α))) : List (Slot α) :=
  match gs with
  | [] => []
  | g :: gs => (none,g) :: (edges.headD [] ++ interleave gs edges.tail)

/-- Replace each selected piece with its tagged subdivision, in label order. -/
public def Selection.render {gs k} (s : Selection gs k)
    (blocks edges : List (List (Slot α))) : List (Slot α) :=
  match s with
  | .done gs => interleave gs edges
  | .skip g tail => (none,g) :: (edges.headD [] ++ tail.render blocks edges.tail)
  | .take _ tail => blocks.headD [] ++ tail.render blocks.tail edges

private theorem interleave_cells (b : Layout α) (take : α → Bool) :
    (interleave b.gaps (b.boundaries take)).flatMap Prod.snd = b.cells := by
  induction b with
  | free => simp [Layout.gaps, Layout.boundaries, interleave, Layout.cells]
  | hold g i p rest ih => simp [Layout.gaps, Layout.boundaries, interleave, Layout.cells, ih]

/-- Subdividing cells preserves their carrier and their physical order. -/
public structure Refines (old new : List Component) : Prop where
  carrier_eq : carrier new = carrier old
  ordered : Ordered old → Ordered new

private theorem Refines.refl (p : List Component) : Refines p p := ⟨rfl,id⟩

private theorem Refines.trans {u v w : List Component} (h : Refines u v)
    (j : Refines v w) : Refines u w :=
  ⟨j.carrier_eq.trans h.carrier_eq, j.ordered ∘ h.ordered⟩

private theorem Refines.append {u v w x : List Component} (h : Refines u v) (j : Refines w x) :
    Refines (u ++ w) (v ++ x) := by
  refine ⟨by simp [carrier_append, h.carrier_eq, j.carrier_eq], ?_⟩
  intro ho
  obtain ⟨a,b,c⟩ := ordered_append_iff.mp ho
  exact ordered_append_iff.mpr ⟨h.ordered a, j.ordered b, by rwa [h.carrier_eq, j.carrier_eq]⟩

private theorem render_refines {gs k} (s : Selection gs k) (blocks edges : List (List (Slot α)))
    (ok : List.Forall₂ (fun p block ↦ Refines p (block.flatMap Prod.snd)) s.pieces blocks) :
    Refines ((interleave gs edges).flatMap Prod.snd)
      ((s.render blocks edges).flatMap Prod.snd) := by
  induction s generalizing edges blocks with
  | done => exact .refl _
  | skip g tail ih =>
    simpa [Selection.render, interleave] using
      (Refines.refl g).append
        ((Refines.refl ((edges.headD []).flatMap Prod.snd)).append (ih _ _ ok))
  | @take g gs k cut tail ih =>
    cases ok with
    | cons h ht =>
      have cutRef : Refines _ (cut.prefix ++ cut.suffix) :=
        ⟨by rw [carrier_append, cut.carrier_prefix_union_suffix], cut.ordered_append⟩
      have step :=
          cutRef.append (Refines.refl
          (((edges.headD []) ++ interleave gs edges.tail).flatMap Prod.snd))
      apply step.trans
      simpa [Selection.render, interleave, List.append_assoc] using h.append (ih _ edges ht)

public theorem Layout.rebuild_refines (b : Layout α) (take : α → Bool) {k} (s : Selection b.gaps k)
    (blocks : List (List (Slot α)))
    (ok : List.Forall₂ (fun p block ↦ Refines p (block.flatMap Prod.snd)) s.pieces blocks) :
    Refines b.cells (Layout.pack (s.render blocks (b.boundaries take))).cells := by
  rw [(Layout.pack_parts _).1, ← interleave_cells b take]
  exact render_refines s _ _ ok

private theorem interleave_perm (gs : List (List Component)) (edges : List (List (Slot α)))
    (len : gs.length = edges.length) :
    (interleave gs edges).Perm (edges.flatten ++ gs.map (fun g ↦ (none,g))) := by
  induction gs generalizing edges with
  | nil => cases edges <;> simp_all [interleave]
  | cons g gs ih =>
    cases edges with
    | nil => simp at len
    | cons e edges =>
      simp only [interleave, List.headD_cons, List.tail_cons, List.flatten_cons, List.map_cons]
      apply List.perm_cons_append_cons
      rw [List.append_assoc]
      exact (ih edges (by simpa using len)).append_left e

/-- Every output slot comes from a selected piece, an old boundary or an unused gap,
with exactly its original multiplicity. -/
public theorem Selection.render_perm {gs k} (s : Selection gs k)
    (blocks edges : List (List (Slot α)))
    (hb : blocks.length = k) (he : edges.length = gs.length) :
    (s.render blocks edges).Perm (blocks.flatten ++ edges.flatten ++ s.unused.map (fun g ↦
      (none,g))) := by
  induction s generalizing edges blocks with
  | done => obtain rfl := List.length_eq_zero_iff.mp hb; exact interleave_perm _ _ he.symm
  | skip g tail ih =>
    cases edges with
    | nil => simp at he
    | cons e edges =>
      simp only [Selection.render, Selection.unused, List.headD_cons, List.tail_cons,
        List.flatten_cons, List.map_cons]
      apply List.perm_cons_append_cons
      rw [List.append_assoc, List.append_assoc]
      have h := ih blocks edges hb (by simpa using he)
      rw [List.append_assoc] at h
      exact (h.append_left e).trans (List.perm_append_comm_assoc ..)
  | take cut tail ih =>
    cases blocks with
    | nil => simp at hb
    | cons b blocks =>
      simpa [Selection.render, Selection.unused, List.append_assoc] using
        (ih blocks edges (by simpa using hb) he).append_left b

end EnvyFreeCake.ConnectedPieces
