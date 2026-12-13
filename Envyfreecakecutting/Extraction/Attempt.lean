/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Discrepancy.Program
public import Envyfreecakecutting.GoLeft.Program

/-!
# One extraction attempt on the saved rounds

If all strips are accepted, the saved rounds and their strips are ready for GoLeft. A
disputed strip instead triggers Core on all other cake. When Discrepancy succeeds the strip
and the leftover cake are ready for the two groups. Otherwise the strip goes back in the
residue and the new Core awards are kept for the next attempt.
-/

namespace EnvyFreeCake.Extraction

open Algolean.Algorithms

variable {n : ℕ}

/-- The three possible continuations retain the pieces and all awards made during the attempt. -/
public inductive Attempt (n : ℕ) where
  | ready (snapshots : List (GoLeft.Snapshot n)) (rest : Piece n)
  | split (allocation : Alloc (Fin n) UnitI) (group : Finset (Fin n)) (strip rest : Piece n)
  | retry (allocation : Alloc (Fin n) UnitI) (rest : Piece n)

/-- Mark the saved awards, then handle the first dispute or collect the matching-round inputs. -/
public noncomputable def attempt (rounds : List (ℕ × Core.Result n)) (piece : Piece n) (block : ℕ)
    {β : Type} (embed : Fin n ↪ β := by exact Function.Embedding.refl _) :
    Prog (RobertsonWebbQuery β) (Option (Attempt n)) := do
  let fraction := Core.Sweep.residueFraction n block
  match ← extract (awardsOf rounds) piece fraction embed with
  | .accepted entries rest =>
    match rounds.mapM (fun (j, r) ↦ GoLeft.Snapshot.ofRound j r entries) with
    | none => return none
    | some snapshots => return some (.ready snapshots rest)
  | .disputed _ _ strip rest =>
    match ← Discrepancy.run strip rest block embed with
    | none => return none
    | some r =>
      let remaining := Discrepancy.remainder r
      match Discrepancy.splitGroup strip remaining fraction with
      | none => return some (.retry r.allocation (strip.join remaining))
      | some group => return some (.split r.allocation group strip remaining)

end EnvyFreeCake.Extraction
