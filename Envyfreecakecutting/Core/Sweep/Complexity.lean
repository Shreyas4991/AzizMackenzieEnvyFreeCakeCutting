/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Core.Sweep.Program
public import Envyfreecakecutting.Core.Complexity
import Envyfreecakecutting.Residue.Cache
import all Envyfreecakecutting.Core.Sweep.Program

/-!
# Query cost of a sweep

Each listed cutter incurs at most the cost of one Core call. Passing the cache between calls
and combining the shares require no queries. Starting from the whole cake also costs one
evaluation per agent to initialize the cache.
-/

namespace EnvyFreeCake.Core.Sweep

open Algolean.Algorithms Residue SubCore.Recursive

variable {tape : List UnitI}

variable {n : ℕ} (a : AllocInstance (Fin n) UnitI)

/-- Bound for an arbitrary list of cutters when the input values are already available. -/
public theorem time_iterate_le (cutters : List (Fin n)) (cache : Fin n → Component → ℝ)
    (cs : List Component) :
    let k := n - 1 + markBound n (n - 1)
    Complexity[a, tape, iterate cutters cache cs] ≤ cutters.length • (⟨n * k, k⟩ : RWCosts) := by
  dsimp only
  induction cutters generalizing tape cs cache with
  | nil => simp [iterate_nil]
  | cons agent rest ih =>
    have step := Core.time_run_le (tape := tape) a agent cache cs
    simp only [iterate_cons, Replay.time_bind, List.length_cons, succ_nsmul']
    cases Value[a, tape, Core.run agent cache cs] with
    | none =>
      simp only [Replay.time_pure, add_zero]
      exact ⟨step.1.trans (Nat.le_add_right ..), step.2.trans (Nat.le_add_right ..)⟩
    | some round =>
      simp only [Replay.time_bind, Replay.time_pure, add_zero]
      have tail := ih (tape := tape.drop Complexity[a, tape, Core.run agent cache cs].marks)
        round.history.cache round.residue
      exact ⟨Nat.add_le_add step.1 tail.1, Nat.add_le_add step.2 tail.2⟩

/-- From scratch the sweep uses at most `n` Core calls and `n` initial evaluations. -/
public theorem time_run_le :
    let k := n - 1 + markBound n (n - 1)
    Complexity[a, tape, run n] ≤ ⟨n + n * (n * k), n * k⟩ := by
  simp only [run, Replay.time_bind, replay_eval_initRows, replay_time_initRows,
    List.drop_zero, time_initRows, List.length_finRange,
    List.length_singleton, Nat.mul_one]
  have h := time_iterate_le (tape := tape) a (List.finRange n) Value[a, initRows (List.finRange n)
      [Component.whole]] [Component.whole]
  constructor
  · simpa using Nat.add_le_add_left h.1 n
  · simpa using h.2

/-- A proportional sweep starting from scratch uses at most `n³ (n²)ⁿ` primitive queries. -/
public theorem total_run_le (hn : 0 < n) :
    let cost := Complexity[a, tape, run n]
    cost.evals + cost.marks ≤ n ^ 3 * (n ^ 2) ^ n := by
  have h := time_run_le (tape := tape) a
  refine (Nat.add_le_add h.1 h.2).trans ?_
  let k := n - 1 + markBound n (n - 1)
  change n + n * (n * k) + n * k ≤ _
  calc
    _ = n * (1 + (n + 1) * k) := by ring
    _ ≤ n * (n ^ 2) ^ (n + 1) := Nat.mul_le_mul_left _ (Core.queryBound_add_one_le hn)
    _ = _ := by ring

end EnvyFreeCake.Core.Sweep
