/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Extraction.Attempt

/-!
# Preparing the saved rounds for GoLeft

Compare every recorded bonus with the current residue. While a bonus lies between
the two thresholds, give its agent turns as cutter. Once the bonuses are separated,
attempt extraction. Keep all awards from cutter turns and retries.
-/

namespace EnvyFreeCake.Extraction.Loop

open Algolean.Algorithms Core.Sweep Discrepancy GoLeft

variable {n : ℕ}

/-- An award paired with the agent who compares it with their own award. -/
public abbrev Comparison (n : ℕ) := Award n × Fin n

/-- Visit each agent's bonus on each of the saved awards. -/
public def comparisons (rounds : List (ℕ × Core.Result n)) : List (Comparison n) :=
  (awardsOf rounds).flatMap fun w ↦ (List.finRange n).map (w, ·)

private noncomputable def inGap (f : ℝ) (p : Piece n) (c : Comparison n) : Bool :=
  let v := p.value c.2
  let bonus := c.1.round.bonus c.2 c.1.owner
  decide (f ^ 2 * v < bonus ∧ bonus < Real.sqrt f * v)

/-- The accumulated awards accompany both outcomes. On success GoLeft also needs the
residue against which the accepted bonuses were compared. -/
public inductive Outcome (n : ℕ) where
  | ready (awards : Alloc (Fin n) UnitI) (before rest : Piece n) (snapshots : List (Snapshot n))
  | split (awards : Alloc (Fin n) UnitI) (members : Finset (Fin n)) (strip rest : Piece n)

/-- Give the chosen cutter up to two blocks of turns, stopping as soon as the chosen
bonus reaches the upper threshold. Return the updated awards and residue. -/
public noncomputable def shrink (agent : Fin n) (bonus upper : ℝ) (fuel : ℕ)
    (A : Alloc (Fin n) UnitI) (p : Piece n)
    {β : Type} (embed : Fin n ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option (Alloc (Fin n) UnitI × Piece n)) := do
  match fuel with
  | 0 => return some (A, p)
  | k + 1 =>
    if upper * p.value agent ≤ bonus then return some (A, p)
    match ← iterate [agent] p.cache p.components embed with
    | none => return none
    | some r => shrink agent bonus upper k (Allocation.union A r.allocation) (remainder r) embed

/-- Each continuing step either clears a bonus from the gap or retries extraction
after a dispute. The last attempt can still succeed when all the fuel has been spent. -/
private noncomputable def visit (rounds : List (ℕ × Core.Result n)) (block fuel : ℕ)
    (A : Alloc (Fin n) UnitI) (p : Piece n)
    {β : Type} (embed : Fin n ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option (Outcome n)) := do
  let f := residueFraction n block
  match (comparisons rounds).find? (inGap f p) with
  | some (w, i) =>
    match fuel with
    | 0 => return none
    | k + 1 =>
      match ← shrink i (w.round.bonus i w.owner) (Real.sqrt f) (2 * block) A p embed with
      | none => return none
      | some (next, rest) => visit rounds block k next rest embed
  | none =>
    match ← attempt rounds p block embed with
    | none => return none
    | some (.ready snaps rest) => return some (.ready A p rest snaps)
    | some (.split extra members strip rest) =>
      return some (.split (Allocation.union A extra) members strip rest)
    | some (.retry extra rest) =>
      match fuel with
      | 0 => return none
      | k + 1 => visit rounds block k (Allocation.union A extra) rest embed

/-- Prepare a fixed list of saved rounds, starting on their common residue. -/
public noncomputable def run (rounds : List (ℕ × Core.Result n)) (block : ℕ) (p : Piece n)
    {β : Type} (embed : Fin n ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option (Outcome n)) :=
  visit rounds block (2 * (comparisons rounds).length) (Allocation.empty _ _) p embed

end EnvyFreeCake.Extraction.Loop
