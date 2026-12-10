/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Selection
import all Envyfreecakecutting.ConnectedPieces.Gaps
import all Envyfreecakecutting.Residue.Basic

/-!
# Recording occupied intervals between rounds

Owners occur in physical order, with a free gap before each owner and one at the end.
Rebuilding a layout joins adjacent free portions whenever an agent releases a piece.
The underlying list of cached cells stays in the same order.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms Residue

public abbrev Slot (α : Type) := Option α × List Component

public inductive Layout (α : Type) where
  | free (gap : List Component)
  | hold (gap : List Component) (agent : α) (piece : List Component) (rest : Layout α)

namespace Layout

variable {α : Type}

public def cells (b : Layout α) : List Component :=
  match b with
  | .free g => g
  | .hold g _ p rest => g ++ (p ++ rest.cells)

public def entries (b : Layout α) : List (α × List Component) :=
  match b with
  | .free _ => []
  | .hold _ i p rest => (i,p) :: rest.entries

private def appendCut (xs ys : List Component) : PrefixCut (xs ++ ys) :=
  match xs with
  | [] => .start
  | c :: cs => .skip c (appendCut cs ys)

private theorem appendCut_parts (xs ys : List Component) :
    (appendCut xs ys).prefix = xs ∧ (appendCut xs ys).suffix = ys := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih => simp [appendCut, ih.1, ih.2]

private def attach {xs ys zs} (x : PrefixCut xs) (y : PrefixCut ys) (rest : Holdings zs)
    (hx : x.suffix = ys) (hy : y.suffix = zs) :
    {h : Holdings xs // h.gaps = x.prefix :: rest.gaps ∧ h.held = y.prefix :: rest.held} := by
  subst ys zs
  exact ⟨.hold x y rest, rfl, rfl⟩

private def putHold (g p : List Component) {cs} (rest : Holdings cs) :=
  attach (appendCut g (p ++ cs)) (appendCut p cs) rest
    (appendCut_parts ..).2 (appendCut_parts ..).2

public def holdings (b : Layout α) : Holdings b.cells :=
  match b with
  | .free g => .free g
  | .hold g _ p rest => (putHold g p rest.holdings).val

public def gaps (b : Layout α) : List (List Component) :=
  match b with
  | .free g => [g]
  | .hold g _ _ rest => g :: rest.gaps

public theorem holdings_parts (b : Layout α) :
    b.holdings.gaps = b.gaps ∧ b.holdings.held = b.entries.map Prod.snd := by
  induction b with
  | free => exact ⟨rfl,rfl⟩
  | hold g i p rest ih =>
    obtain ⟨hg, hp⟩ := (putHold g p rest.holdings).property
    exact ⟨hg.trans (by rw [(appendCut_parts ..).1, ih.1]; rfl),
      hp.trans (by rw [(appendCut_parts ..).1, ih.2]; rfl)⟩

private def prepend (g : List Component) (b : Layout α) : Layout α :=
  match b with
  | .free tail => .free (g ++ tail)
  | .hold tail i p rest => .hold (g ++ tail) i p rest

/-- Turn tagged cells back into free gaps separated by occupied intervals. -/
public def pack (slots : List (Slot α)) : Layout α :=
  match slots with
  | [] => .free []
  | (none,g) :: rest => (pack rest).prepend g
  | (some i,p) :: rest => .hold [] i p (pack rest)

public def ownerEntry (s : Slot α) : Option (α × List Component) :=
  s.1.map fun i ↦ (i,s.2)

public theorem pack_parts (slots : List (Slot α)) :
    (pack slots).cells = slots.flatMap Prod.snd ∧
      (pack slots).entries = slots.filterMap ownerEntry := by
  induction slots with
  | nil => exact ⟨rfl,rfl⟩
  | cons slot slots ih =>
    rcases slot with ⟨_ | i,p⟩
    · have join (b : Layout α) : (b.prepend p).cells = p ++ b.cells ∧
        (b.prepend p).entries = b.entries := by
        cases b <;> simp [prepend, cells, entries, List.append_assoc]
      exact ⟨(join _).1.trans (congrArg (p ++ ·) ih.1), (join _).2.trans ih.2⟩
    · simp [pack, cells, entries, ownerEntry, ih.1, ih.2]

/-- At each gap's right edge, keep or release the old occupant. -/
public def boundaries (b : Layout α) (take : α → Bool) : List (List (Slot α)) :=
  match b with
  | .free _ => [[]]
  | .hold _ i p rest => [(if take i then none else some i, p)] :: rest.boundaries take

end Layout
end EnvyFreeCake.ConnectedPieces
