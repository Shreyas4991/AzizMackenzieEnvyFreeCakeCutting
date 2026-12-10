/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Round.Program

/-!
# The ConnectedPieces protocol

Each agent gets one turn. An agent who already holds a piece skips their turn. Otherwise
they cut candidates and run a round. A single agent receives the whole cake immediately.
The result records the final shares and the intervals still free.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms Residue

variable {n : ℕ}

/-- Visit the agents in order, running a round whenever the current agent has no piece. -/
public noncomputable def iterate (agents : List (Fin n)) (totals : Fin n → ℝ) (b : State n) :
    Prog (RobertsonWebbQuery (Fin n)) (Option (State n)) :=
  match agents with
  | [] => pure (some b)
  | agent :: rest => do
    match b.held agent with
    | some _ => iterate rest totals b
    | none =>
      match ← Round.run agent totals b with
      | none => return none
      | some next => iterate rest totals next

/-- The allocated shares and the unallocated cells in physical order. -/
public structure Result (n : ℕ) where
  allocation : Alloc (Fin n) UnitI
  residue : List Component

private def finish (b : State n) : Result n where
  allocation := ⟨fun i ↦ carrier ((b.held i).getD []), fun _ ↦ measurableSet_carrier _⟩
  residue := b.layout.gaps.flatten

private def whole (n : ℕ) : Result n := ⟨⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ⟩, []⟩

/-- Run Algorithm 6 from scratch. For two or more agents the initial queries measure the
whole cake once per agent. -/
public noncomputable def run (n : ℕ) : Prog (RobertsonWebbQuery (Fin n)) (Option (Result n)) := do
  if n = 1 then return some (whole n)
  let agents := List.finRange n
  let rows ← initRows agents [Component.whole]
  let totals i := rows i Component.whole
  return (← iterate agents totals (State.start totals)).map finish

end EnvyFreeCake.ConnectedPieces
