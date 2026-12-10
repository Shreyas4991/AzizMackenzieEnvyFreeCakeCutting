/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.ConnectedPieces.Loop.Program
public import Envyfreecakecutting.ConnectedPieces.Round.Complexity
import Envyfreecakecutting.Residue.Cache
import all Envyfreecakecutting.ConnectedPieces.Loop.Program

/-!
# Query cost of ConnectedPieces

The loop makes at most one round call per listed agent. Skipping a holder and reading out
the final allocation use no queries. Starting from scratch also costs one evaluation per
agent to measure the whole cake, except when the single agent receives it immediately.
-/

namespace EnvyFreeCake.ConnectedPieces

open Algolean.Algorithms Residue SubCore.Recursive

variable {n : ℕ} (a : AllocInstance (Fin n) UnitI)

/-- A list of scheduled turns costs at most one round per turn. -/
public theorem time_iterate_le (agents : List (Fin n)) (totals : Fin n → ℝ) (b : State n) :
    let k := n + markBound n (n - 1)
    Complexity[a, iterate agents totals b] ≤ agents.length • (⟨n * k, k⟩ : RWCosts) := by
  dsimp only
  induction agents generalizing b with
  | nil => simp [iterate]
  | cons agent rest ih =>
    simp only [iterate, List.length_cons, succ_nsmul']
    cases b.held agent with
    | some p =>
      have tail := ih b
      exact ⟨tail.1.trans (Nat.le_add_left ..), tail.2.trans (Nat.le_add_left ..)⟩
    | none =>
      have step := Round.time_run_le a agent totals b
      rw [Prog.time_bind]
      cases Value[a, Round.run agent totals b] with
      | none =>
        simp only [Prog.time_pure, add_zero]
        exact ⟨step.1.trans (Nat.le_add_right ..), step.2.trans (Nat.le_add_right ..)⟩
      | some next => exact ⟨Nat.add_le_add step.1 (ih next).1, Nat.add_le_add step.2 (ih next).2⟩

@[simp] public theorem time_run_one (a : AllocInstance (Fin 1) UnitI) : Complexity[a,
    run 1] = 0 := by
  simp [run]

/-- From scratch the protocol makes at most `n` initial evaluations and `n` round calls. -/
public theorem time_run_le :
    let k := n + markBound n (n - 1)
    Complexity[a, run n] ≤ ⟨n + n * (n * k), n * k⟩ := by
  by_cases hn : n = 1
  · subst n
    simp
  let rows := Value[a, initRows (List.finRange n) [Component.whole]]
  let totals i := rows i Component.whole
  have h := time_iterate_le a (List.finRange n) totals (State.start totals)
  simp only [run, hn, ↓reduceIte, Prog.time_bind, Prog.time_pure, add_zero, time_initRows,
    List.length_singleton, Nat.mul_one, List.length_finRange]
  exact ⟨by simpa using Nat.add_le_add_left h.1 n, by simpa using h.2⟩

/-- Total primitive queries, including whole-cake measurements and the SubCore calls. -/
public theorem total_run_le :
    let k := n + markBound n (n - 1)
    let cost := Complexity[a, run n]
    cost.evals + cost.marks ≤ n * (1 + (n + 1) * k) := by
  exact (Nat.add_le_add (time_run_le a).1 (time_run_le a).2).trans_eq (by dsimp; ring)

end EnvyFreeCake.ConnectedPieces
