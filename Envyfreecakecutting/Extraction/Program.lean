/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Core.Program

/-!
# Marking the residue for a saved award

Each interested agent marks a prefix worth their bonus over the owner of the award. Earlier
marks divide the residue into strips. To place the next mark we skip whole strips using their
recorded values and cut inside the first strip that reaches the target. Each strip remembers
the agent at its right end. Cake beyond the last mark stays in the residue.
-/

namespace EnvyFreeCake.Extraction

open Algolean.Algorithms Residue

/-- An ordered piece of cake and the interval values recorded for its current components. -/
public structure Piece (n : ℕ) where
  components : List Component
  cache : Fin n → Component → ℝ

variable {n : ℕ}

/-- An agent's recorded value for the whole piece. -/
public noncomputable def Piece.value (piece : Piece n) (agent : Fin n) : ℝ :=
  (piece.components.map (piece.cache agent)).sum

/-- Strips from left to right, ending with all the cake beyond the last mark. -/
public inductive Marks (n : ℕ) where
  | rest (piece : Piece n)
  | strip (agent : Fin n) (piece : Piece n) (tail : Marks n)

/-- Total recorded value of all strips, including the final unmarked piece. -/
public noncomputable def Marks.total (marks : Marks n) (agent : Fin n) : ℝ :=
  match marks with
  | .rest p => p.value agent
  | .strip _ p tail => p.value agent + tail.total agent

/-- Split one strip at the requested value and record both sides for all agents. -/
private noncomputable def cut (agent : Fin n) (piece : Piece n) (target : ℝ)
    {β : Type} (embed : Fin n ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Piece n × Piece n) := do
  let k ← splitPrefix agent (piece.cache agent) piece.components target (embed := embed)
  let rows ← k.refreshRows (List.finRange n) piece.cache (embed := embed)
  return (⟨k.prefix, rows⟩, ⟨k.suffix, rows⟩)

/-- Insert a mark, keeping the other agents' existing marks in place. -/
public noncomputable def Marks.insert (marks : Marks n) (agent : Fin n) (target : ℝ)
    {β : Type} (embed : Fin n ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Marks n) := do
  match marks with
  | .rest piece =>
    let (left, right) ← cut agent piece target embed
    return .strip agent left (.rest right)
  | .strip owner piece tail =>
    if target ≤ piece.value agent then
      let (left, right) ← cut agent piece target embed
      return .strip agent left (.strip owner right tail)
    let rest ← tail.insert agent (target - piece.value agent) embed
    return .strip owner piece rest

/-- Place the requested marks in the given order, reusing all values obtained so far. -/
private noncomputable def markAgents (agents : List (Fin n)) (target : Fin n → ℝ)
    (marks : Marks n)
    {β : Type} (embed : Fin n ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Marks n) := do
  match agents with
  | [] => return marks
  | i :: rest => markAgents rest target (← marks.insert i (target i) embed) embed

/-- The nonowners whose bonus is small enough to request a mark, in insertion order. -/
public noncomputable def markers (round : Core.Result n) (owner : Fin n) (piece : Piece n)
    (fraction : ℝ) : List (Fin n) :=
  (List.finRange n).reverse.filter fun i ↦
    decide (i ≠ owner ∧ round.bonus i owner < fraction * piece.value i)

/-- Mark the residue for one award. An agent qualifies if their bonus is strictly below
the given fraction of their residue value. Higher agent numbers go first so a new mark
at an existing boundary precedes the older mark in agent order. -/
public noncomputable def markAward (round : Core.Result n) (owner : Fin n) (piece : Piece n)
    (fraction : ℝ)
    {β : Type} (embed : Fin n ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Marks n) := do
  markAgents (markers round owner piece fraction) (fun i ↦ round.bonus i owner) (.rest piece) embed

end EnvyFreeCake.Extraction
