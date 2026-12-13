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

/-- The fraction of the residue's value that can remain after an agent cuts `block` times. -/
public noncomputable abbrev residueFraction (n block : ℕ) : ℝ := (((n : ℝ) - 2) / n) ^ block

/-- The accumulated shares and the inputs available to a subsequent call of Core. -/
public structure Result (n : ℕ) where
  allocation : Alloc (Fin n) UnitI
  residue : List Component
  cache : Fin n → Component → ℝ

private def start (cache : Fin n → Component → ℝ) (cs : List Component) : Result n :=
  ⟨⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty⟩, cs, cache⟩

private def combine (round : Core.Result n) (tail : Result n) : Result n :=
  { tail with allocation := Allocation.union round.allocation tail.allocation }

/-- Run Core for each turn and combine its result with the results of the remaining turns. -/
private noncomputable def foldRounds {ι σ : Type} (cutter : ι → Fin n)
    (done : (Fin n → Component → ℝ) → List Component → σ) (add : ι → Core.Result n → σ → σ)
    (turns : List ι) (cache : Fin n → Component → ℝ) (cs : List Component)
    {β : Type} (embed : Fin n ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option σ) :=
  match turns with
  | [] => pure (some (done cache cs))
  | turn :: rest => do
    match ← Core.run (cutter turn) cache cs embed with
    | none => return none
    | some round =>
      return match ← foldRounds cutter done add rest round.history.cache round.residue embed with
        | none => none
        | some tail => some (add turn round tail)

/-- Run the cutters in list order, starting with cached values on the given residue. -/
public noncomputable def iterate (cutters : List (Fin n)) (cache : Fin n → Component → ℝ)
    (cs : List Component)
    {β : Type} (embed : Fin n ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option (Result n)) :=
  foldRounds id start (fun _ ↦ combine) cutters cache cs embed

private theorem iterate_nil (cache : Fin n → Component → ℝ) (cs : List Component) :
    iterate [] cache cs = pure (some (start cache cs)) := rfl

private theorem iterate_cons (agent : Fin n) (rest : List (Fin n))
    (cache : Fin n → Component → ℝ) (cs : List Component) :
    iterate (agent :: rest) cache cs = (do
      match ← Core.run agent cache cs with
      | none => return none
      | some round =>
        return match ← iterate rest round.history.cache round.residue with
          | none => none
          | some tail => some (combine round tail)) := by
  rw [iterate, foldRounds]
  apply bind_congr
  rintro (_ | round)
  · rfl
  · apply bind_congr
    rintro (_ | tail) <;> rfl

/-- Give every agent a block of the same number of consecutive turns as cutter. -/
public def cutterBlocks (n block : ℕ) : List (Fin n) :=
  (List.finRange n).flatMap (List.replicate block)

/-- Starting with the whole cake, give each agent one turn as cutter. -/
public noncomputable def run (n : ℕ) :
    Prog (RobertsonWebbQuery (Fin n)) (Option (Result n)) := do
  let cache ← initRows (List.finRange n) [Component.whole]
  iterate (List.finRange n) cache [Component.whole]

end EnvyFreeCake.Core.Sweep
