/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Core.Sweep.Program
import all Envyfreecakecutting.Core.Sweep.Program

/-!
# Keeping selected rounds of a sweep

Number the rounds starting at one. When a requested round finishes, keep its Core result
so that a later step can look up the pieces and their recorded values. Requests beyond the
last round are ignored.
-/

namespace EnvyFreeCake.Core.Sweep

open Algolean.Algorithms Residue

variable {n : ℕ}

/-- The final sweep result and the selected Core results in the order the rounds took place. -/
public structure WithSnapshots (n : ℕ) where
  final : Result n
  snapshots : List (ℕ × Core.Result n)

private def save (keep : Finset ℕ) (turn : Fin n × ℕ) (round : Core.Result n)
    (tail : WithSnapshots n) : WithSnapshots n :=
  ⟨combine round tail.final,
    if turn.2 ∈ keep then (turn.2, round) :: tail.snapshots else tail.snapshots⟩

/-- Run the cutters in order and keep the requested rounds. Numbering starts at one
unless continuing an earlier sweep. -/
public noncomputable def iterateWithSnapshots (keep : Finset ℕ) (cutters : List (Fin n))
    (cache : Fin n → Component → ℝ) (cs : List Component) (firstRound : ℕ := 1)
    {β : Type} (embed : Fin n ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option (WithSnapshots n)) :=
  foldRounds Prod.fst (fun rows ds ↦ ⟨start rows ds, []⟩) (save keep)
    (cutters.zipIdx firstRound) cache cs embed

/-- Start with the whole cake, give each agent one turn, and keep the requested rounds. -/
public noncomputable def runWithSnapshots (n : ℕ) (keep : Finset ℕ) :
    Prog (RobertsonWebbQuery (Fin n)) (Option (WithSnapshots n)) := do
  let cache ← initRows (List.finRange n) [Component.whole]
  iterateWithSnapshots keep (List.finRange n) cache [Component.whole]

end EnvyFreeCake.Core.Sweep
