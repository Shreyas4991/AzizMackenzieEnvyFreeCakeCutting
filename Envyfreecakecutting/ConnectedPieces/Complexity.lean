/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Program
import Envyfreecakecutting.Residue.Cache
import all Envyfreecakecutting.ConnectedPieces.Program
import all Envyfreecakecutting.EqualPieces.CachedProgram

/-!
# Query cost of cutting candidates

Skipping a gap uses only cached values. Selecting a candidate uses at most one mark and
one evaluation for each agent to update the cache. A cutter using length makes no marks.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms Residue

variable {n : ℕ} (a : AllocInstance (Fin n) UnitI) (agent : Fin n)

private theorem time_collect (mode : Bool) (target : ℝ) (k : ℕ) (gs : List (List Component))
    (cache : Fin n → Component → ℝ) :
    Complexity[a, collect agent mode target k gs cache] ≤ ⟨k * n, if mode then 0 else k⟩ := by
  match k, gs with
  | 0, gs => simp [collect]
  | k + 1, [] => simp [collect]
  | k + 1, g :: gs =>
    rw [collect]
    split
    · let cut := Value[a, EqualPieces.nextCut agent mode target g (cache agent)]
      let rows := Value[a, cut.refreshRows (List.finRange n) cache]
      have step : Complexity[a, EqualPieces.nextCut agent mode target g (cache agent)] ≤
          ⟨0, if mode then 0 else 1⟩ := by
        cases mode with
        | true => exact le_rfl
        | false => simpa [EqualPieces.nextCut] using
          time_splitPrefix_le (tape := []) a agent (cache agent) g target
      have refresh : Complexity[a, cut.refreshRows (List.finRange n) cache] ≤ ⟨n, 0⟩ := by
        rw [PrefixCut.time_refreshRows]
        cases cut.hasSplit <;> simp
      have tail := time_collect mode target k (cut.suffix :: gs) rows
      simp only [Prog.time_bind, Prog.time_pure, add_zero]
      constructor
      · simpa [Nat.succ_mul, Nat.add_comm] using
          Nat.add_le_add step.1 (Nat.add_le_add refresh.1 tail.1)
      · have marks := Nat.add_le_add step.2 (Nat.add_le_add refresh.2 tail.2)
        exact marks.trans_eq (by cases mode <;> simp [Nat.add_comm])
    · simpa only [Prog.time_bind, Prog.time_pure, add_zero] using
        time_collect mode target (k + 1) gs cache
termination_by (k, gs.length)

/-- Preparing the `n` candidates uses at most `n²` evaluations and `n` marks. -/
public theorem time_candidates_le {cs : List Component} (h : Holdings cs) (total : ℝ)
    (cache : Fin n → Component → ℝ) :
    Complexity[a, candidates agent h total cache] ≤ ⟨n ^ 2, if total = 0 then 0 else n⟩ := by
  simpa [candidates, sq] using time_collect a agent (decide (total =
    0)) (targetShare n cs total) n h.gaps cache

end EnvyFreeCake.ConnectedPieces
