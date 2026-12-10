/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Allocation
public import Envyfreecakecutting.Core.Program

/-!
# Running Core once for each listed cutter

Each round passes its remaining intervals and their cached values to the next cutter. Agents
keep the union of their shares from all rounds. A full sweep starts with the whole unit
interval, measures it once for each agent, and gives every agent one turn as cutter.
-/

namespace EnvyFreeCake.Core.Sweep

open Algolean.Algorithms Residue

variable {n : ℕ}

/-- The accumulated shares and the inputs available to a subsequent call of Core. -/
public structure Result (n : ℕ) where
  allocation : Alloc (Fin n) UnitI
  residue : List Component
  cache : Fin n → Component → ℝ

private def start (cache : Fin n → Component → ℝ) (cs : List Component) : Result n :=
  ⟨⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty⟩, cs, cache⟩

private def combine (round : Core.Result n) (tail : Result n) : Result n :=
  { tail with allocation := Allocation.union round.allocation tail.allocation }

/-- Run the cutters in list order, starting with cached values on the given residue. -/
public noncomputable def iterate (cutters : List (Fin n)) (cache : Fin n → Component → ℝ)
    (cs : List Component) : Prog (RobertsonWebbQuery (Fin n)) (Option (Result n)) :=
  match cutters with
  | [] => pure (some (start cache cs))
  | agent :: rest => do
    match ← Core.run agent cache cs with
    | none => return none
    | some round =>
      return match ← iterate rest round.history.cache round.residue with
        | none => none
        | some tail => some (combine round tail)

/-- Starting with the whole cake, give each agent one turn as cutter. -/
public noncomputable def run (n : ℕ) : Prog (RobertsonWebbQuery (Fin n)) (Option (Result n)) := do
  let cache ← initRows (List.finRange n) [Component.whole]
  iterate (List.finRange n) cache [Component.whole]

end EnvyFreeCake.Core.Sweep
