/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Extraction.Loop.Preparation

/-!
# Separating a group for the next smaller call

Generate and prepare saved rounds. If Discrepancy separates two groups, both receive
their own piece to divide. Otherwise GoLeft exchanges awards and a final sweep gives
the selected group the right to divide the remaining cake.
-/

namespace EnvyFreeCake.Main.Separation

open Algolean.Algorithms Extraction Core.Sweep GoLeft Discrepancy

variable {n : ℕ}

/-- The division already made and the cake that the smaller calls can now allocate. -/
public inductive Outcome (n : ℕ) where
  | dominated (group : Finset (Fin n)) (division : Division n)
  | split (awards : Alloc (Fin n) UnitI) (group : Finset (Fin n)) (strip rest : Piece n)

/-- Prepare a non-base instance of Main for recursion. The smaller-group division
used by GoLeft receives just its pool of strips. -/
public noncomputable def run [NeZero n] {α : Type} (share : Share n α) (p : Piece n)
    (embed : Fin n ↪ α := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery α) (Option (Outcome n)) := do
  match ← Loop.prepare n p embed with
  | none => return none
  | some (record, .split A members strip rest) =>
    return some (.split (Allocation.union record.final.allocation A) members strip rest)
  | some (_, .ready previous _ rest snaps) =>
    match ← GoLeft.run share snaps rest previous with
    | none => return none
    | some (group, d) =>
      let block := blockLength n (Loop.snapshotCount n * n)
      match ← iterate (cutterBlocks n (2 * block)) d.rest.cache d.rest.components embed with
      | none => return none
      | some r =>
        return some (.dominated group ⟨Allocation.union d.allocation r.allocation, remainder r⟩)

end EnvyFreeCake.Main.Separation
