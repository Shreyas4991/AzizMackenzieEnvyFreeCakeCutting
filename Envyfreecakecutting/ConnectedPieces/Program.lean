/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Gaps
public import Envyfreecakecutting.EqualPieces.CachedProgram
import all Envyfreecakecutting.EqualPieces.CachedProgram

/-!
# Cutting the candidates for ConnectedPieces

An agent without a piece scans the free gaps from left to right. Whenever a gap has enough
value, the agent takes one target share from its left edge and continues in its suffix.
Smaller gaps stay free. A zero whole-cake value makes the scan use physical length instead.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms Residue

/-- A record of where the candidates were cut. It also retains the unselected cake. -/
public inductive Selection : List (List Component) → ℕ → Type where
  | done (gs) : Selection gs 0
  | skip {gs k} (g : List Component) (tail : Selection gs (k + 1)) : Selection (g :: gs) (k + 1)
  | take {g gs k} (cut : PrefixCut g) (tail : Selection (cut.suffix :: gs) k) : Selection
    (g :: gs) (k + 1)

/-- The selected pieces in physical order. -/
public def Selection.pieces {gs k} (s : Selection gs k) : List (List Component) :=
  match s with
  | .done _ => []
  | .skip _ tail => tail.pieces
  | .take cut tail => cut.prefix :: tail.pieces

/-- Gaps and suffixes that were passed over or left after the last candidate. -/
public def Selection.unused {gs k} (s : Selection gs k) : List (List Component) :=
  match s with
  | .done gaps => gaps
  | .skip g tail => g :: tail.unused
  | .take _ tail => tail.unused

private noncomputable def cachedMass (byLength : Bool) (row : Component → ℝ)
    (g : List Component) : ℝ :=
  if byLength then physicalLength g else (g.map row).sum

/-- Scan the free gaps for the next candidate until all requested candidates have been cut. -/
private noncomputable def collect {n : ℕ} (agent : Fin n) (byLength : Bool) (target : ℝ)
    (k : ℕ) (gs : List (List Component)) (cache : Fin n → Component → ℝ)
    (useLength : Fin n → Bool := fun _ ↦ false) :
    Prog (RobertsonWebbQuery (Fin n)) (Option (Selection gs k × (Fin n → Component → ℝ))) :=
  match k, gs with
  | 0, gs => pure (some (.done gs, cache))
  | _ + 1, [] => pure none
  | k + 1, g :: gs => do
    if target ≤ cachedMass byLength (cache agent) g then
      let cut ← EqualPieces.nextCut agent byLength target g (cache agent) useLength
      let rows ← cut.refreshRows (List.finRange n) cache useLength
      return match ← collect agent byLength target k (cut.suffix :: gs) rows useLength with
        | none => none
        | some (s, final) => some (.take cut s, final)
    else
      return match ← collect agent byLength target (k + 1) gs cache useLength with
        | none => none
        | some (s, final) => some (.skip g s, final)
termination_by (k, gs.length)

/-- The target for a requesting agent, measured in value or, for a zero total, in length. -/
public noncomputable def targetShare (n : ℕ) (cs : List Component) (total : ℝ) : ℝ :=
  (if total = 0 then physicalLength cs else total) / (3 * n)

/-- Read the recorded whole-cake value and cut one candidate per agent. Return the updated
cache for SubCore and the cut record for restoring any unclaimed cake. -/
public noncomputable def candidates {n : ℕ} (agent : Fin n) {cs} (h : Holdings cs)
    (total : ℝ) (cache : Fin n → Component → ℝ) :
    Prog (RobertsonWebbQuery (Fin n)) (Option (Selection h.gaps n × (Fin n → Component → ℝ))) :=
  let byLength := decide (total = 0)
  collect agent byLength (targetShare n cs total) n h.gaps cache

end EnvyFreeCake.ConnectedPieces
