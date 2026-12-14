/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Round.Program
public import Envyfreecakecutting.Core.Complexity
import all Envyfreecakecutting.ConnectedPieces.Complexity
import all Envyfreecakecutting.ConnectedPieces.Round.LengthExecution
import all Envyfreecakecutting.ConnectedPieces.Round.Program

/-!
# Query cost of a ConnectedPieces round

Cutting candidates and running SubCore are the only steps that issue queries. Comparisons use
the updated cache, and rebuilding the free gaps uses the recorded subdivisions.
-/

namespace EnvyFreeCake.ConnectedPieces.Round

open Algolean.Algorithms Residue SubCore.Recursive

/-- With the starting rows already cached, a round uses at most one evaluation per agent
for each possible mark in candidate cutting and SubCore. -/
public theorem time_run_le {n : ℕ} (a : AllocInstance (Fin n) UnitI) (agent : Fin n)
    (totals : Fin n → ℝ) (b : State n) :
    let k := n + markBound n (n - 1)
    Complexity[a, run agent totals b] ≤ ⟨n * k, k⟩ := by
  let v := effectiveProfile a totals
  let t := effectiveTotal (totals agent)
  let first := prepare agent b t
  have cut : Complexity[v, first] ≤ ⟨n * n,n⟩ := by
    have hc := time_collect v agent (decide (t =
        0)) (targetShare n b.layout.cells t) n b.layout.gaps b.cache
    exact ⟨hc.1, hc.2.trans (by change (if decide (t = 0) then 0 else n) ≤ n; split <;> omega)⟩
  let finishCall := allocate agent (effectiveTotal ∘ totals) b
  have tail (sr) : Complexity[v, finishCall sr] ≤ ⟨n * markBound n (n-1),markBound n (n-1)⟩ := by
    match sr with
    | none => simp [finishCall, allocate]
    | some (s, rows) =>
      have sub := Core.time_offer_le (tape := []) v agent rows s.piece
      simp only [finishCall, allocate, Prog.time_bind]
      split <;> simpa using sub
  apply (time_run_le_effective a agent totals b).trans
  rw [run_effectiveTotal]
  change Complexity[v, first >>= finishCall] ≤ _
  rw [Prog.time_bind, Nat.mul_add]
  exact ⟨Nat.add_le_add cut.1 (tail _).1, Nat.add_le_add cut.2 (tail _).2⟩

end EnvyFreeCake.ConnectedPieces.Round
