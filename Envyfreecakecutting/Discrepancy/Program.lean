/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Extraction.Program
public import Envyfreecakecutting.Core.Sweep.Program

/-!
# Comparing a disputed strip with the remaining cake

Keep the disputed strip aside and run Core on the rest. An agent who values the strip
between one nth and n times the residue gets another block of turns as cutter. This makes
the residue small enough for that agent to prefer the strip by the required factor. The
program decides whom to ask using the interval values already recorded by Core.
-/

namespace EnvyFreeCake.Discrepancy

open Algolean.Algorithms Extraction Residue Core.Sweep

variable {n : ℕ}

/-- The residue and its measured interval values after a sweep. -/
public def remainder (r : Result n) : Piece n := ⟨r.residue, r.cache⟩

/-- Agents who value the strip at least n times as much as the residue. -/
public noncomputable def group (strip rest : Piece n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ n * rest.value i ≤ strip.value i

private noncomputable def middle (strip rest : Piece n) (i : Fin n) : Bool :=
  decide (rest.value i ≤ n * strip.value i ∧ strip.value i < n * rest.value i)

/-- Give successive blocks of cutter turns to agents who still fall between the two
thresholds. Each such agent can be selected at most once on valid input. -/
private noncomputable def closeGap (strip : Piece n) (block : ℕ) (fuel : ℕ) (r : Result n)
    {β : Type} (embed : Fin n ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option (Result n)) := do
  match fuel with
  | 0 => return some r
  | k + 1 =>
    match (List.finRange n).find? (middle strip (remainder r)) with
    | none => return some r
    | some agent =>
      match ← iterate (List.replicate block agent) r.cache r.residue embed with
      | none => return none
      | some next =>
        closeGap strip block k
          { next with allocation := Allocation.union r.allocation next.allocation } embed

/-- Discrepancy starts on the entire residue except the disputed strip, including earlier
extractions that have been put back. Give everyone a block of turns before closing the gap. -/
public noncomputable def run (strip rest : Piece n) (block : ℕ)
    {β : Type} (embed : Fin n ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option (Result n)) := do
  let cutters := cutterBlocks n block
  match ← iterate cutters rest.cache rest.components embed with
  | none => return none
  | some r => closeGap strip block n r embed

/-- When everyone regards the strip as significant, restore it and restart extraction.
Otherwise give the strip to the high-value group and the residue to its complement. -/
public noncomputable def splitGroup (strip rest : Piece n) (fraction : ℝ) :
    Option (Finset (Fin n)) :=
  if ∀ i, fraction * rest.value i ≤ strip.value i then none else some (group strip rest)

end EnvyFreeCake.Discrepancy
