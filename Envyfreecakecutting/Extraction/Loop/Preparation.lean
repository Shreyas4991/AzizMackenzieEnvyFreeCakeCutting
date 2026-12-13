/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Extraction.Loop.Program
public import Envyfreecakecutting.Core.Sweep.Snapshots.Program
public import Envyfreecakecutting.Extraction.Bounds

/-!
# Generating the saved rounds

Cycle through the agents, recording enough Core rounds to guarantee the collection
of matching extraction orders that GoLeft needs. The later cutter turns
reduce the residue and leave these saved rounds available for GoLeft.
-/

namespace EnvyFreeCake.Extraction.Loop

open Algolean.Algorithms Core.Sweep Residue

/-- This many rounds guarantee a full GoLeft working set by the pigeonhole principle. -/
public def snapshotCount (n : ℕ) : ℕ := (n + 1) ^ ((n - 1) * n) * GoLeft.workingSize n

private def cutters (n : ℕ) [NeZero n] : List (Fin n) :=
  List.ofFn fun j : Fin (snapshotCount n) ↦ Fin.ofNat n j.val

/-- Generate all the snapshots, retain their original awards, and prepare the residue
by the bounded extraction loop. -/
public noncomputable def prepare (n : ℕ) [NeZero n] (p : Piece n)
    {β : Type} (embed : Fin n ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option (WithSnapshots n × Outcome n)) := do
  let turns := cutters n
  match ← iterateWithSnapshots (Finset.range turns.length) turns p.cache p.components 0 embed with
  | none => return none
  | some record =>
    let block := blockLength n (record.snapshots.length * n)
    match ← run record.snapshots block (Discrepancy.remainder record.final) embed with
    | none => return none
    | some out => return some (record, out)

end EnvyFreeCake.Extraction.Loop
