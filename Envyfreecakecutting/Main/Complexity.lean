/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Main.Program
public import Envyfreecakecutting.Agents.Extraction
public import Envyfreecakecutting.Extraction.Loop.Complexity
public import Envyfreecakecutting.GoLeft.Complexity
import Envyfreecakecutting.Residue.Cache
import all Envyfreecakecutting.Extraction.Loop.Complexity
import all Envyfreecakecutting.Main.Program
import all Envyfreecakecutting.Main.Separation.Program

/-!
# Query costs of recursive Main

Each call pays for its saved rounds, extraction, the GoLeft pools and a final sweep.
Up to two more groups divide the cake left over. A child reuses the rows it receives,
so only the initial call pays to measure the whole interval.
-/

namespace EnvyFreeCake.Main

open Algolean.Algorithms Extraction Extraction.Loop Core.Sweep GoLeft Residue

attribute [local instance] orderedCosts

variable {α : Type} {n : ℕ} (a : AllocInstance α UnitI)

/-- Budget for separating a group, given an upper bound on one smaller division. -/
public def separationCost (n : ℕ) (child : RWCosts) : RWCosts :=
  let rounds := snapshotCount n
  let awards := rounds * n
  let block := blockLength n awards
  let prepare := rounds • coreCost n + (2 * (awards * n) + 1) • visitCost n awards block
  prepare + ((n * (n - 1)) • child + (n * (2 * block)) • coreCost n)

/-- A bound for both query counts on a piece whose rows are already available. -/
public def bound (n : ℕ) : RWCosts :=
  match n with
  | 0 | 1 => 0
  | 2 => coreCost 2
  | k + 3 =>
    let child := bound (k + 2)
    separationCost (k + 3) child + (child + child)

@[simp] public theorem bound_zero : bound 0 = 0 := by rfl

@[simp] public theorem bound_one : bound 1 = 0 := by rfl

@[simp] public theorem bound_two : bound 2 = coreCost 2 := by rfl

/-- Beyond the base cases, pay for separation and at most two final recursive calls. -/
public theorem bound_add_three (k : ℕ) :
    bound (k + 3) = separationCost (k + 3) (bound (k + 2)) +
      (bound (k + 2) + bound (k + 2)) := by rfl

public theorem bound_mono : Monotone bound := by
  apply monotone_nat_of_le_succ
  intro n
  match n with
  | 0 => exact le_rfl
  | 1 => exact cost_nonneg _
  | k + 2 =>
    rw [bound_add_three]
    exact (le_add_of_nonneg_right (cost_nonneg _)).trans (le_add_of_nonneg_left (cost_nonneg _))

private theorem time_separation_le [NeZero n] (embed : Fin n ↪ α) (p : Piece n)
    (share : Share n α) (b : RWCosts)
    (cost : ∀ xs, ∀ q, Complexity[a, share xs q] ≤ b) :
    Complexity[a, Separation.run share p embed] ≤ separationCost n b := by
  rw [Separation.run, Prog.time_bind, (prepare_embed a embed p).2, separationCost]
  apply add_le_add (time_prepare_le ..)
  split
  · exact cost_nonneg _
  · exact cost_nonneg _
  · simp only [Prog.time_bind]
    apply add_le_add (time_run_le_of_share a share b _ _ (fun xs _ ↦ cost xs) _)
    split
    · exact cost_nonneg _
    · rename_i group d _
      let turns := cutterBlocks n (2 * blockLength n (snapshotCount n * n))
      have final := time_iterate_le (restrict a embed) turns d.rest.cache d.rest.components
      simp only [turns, length_cutterBlocks] at final
      simp only [Prog.time_bind, (iterate_embed a embed _ _ _).2]
      split <;> simpa only [Prog.time_pure, add_zero, coreCost] using final

private theorem time_finish_le [NeZero n] (embed : Fin n ↪ α) (p : Piece n)
    (share : Share n α) (b : RWCosts)
    (cost : ∀ xs, ∀ q, Complexity[a, share xs q] ≤ b) :
    Complexity[a, finish embed share p] ≤ separationCost n b + (b + b) := by
  rw [finish, Prog.time_bind]
  apply add_le_add (time_separation_le a embed p share b cost)
  split
  · exact cost_nonneg _
  · simp only [Prog.time_bind, Prog.time_pure, add_zero]
    exact (cost ..).trans (le_add_of_nonneg_right (cost_nonneg _))
  · simp only [Prog.time_bind, Prog.time_pure, add_zero]
    exact add_le_add (cost ..) (cost ..)

/-- The bound applies even before imposing any validity conditions on the input rows. -/
public theorem time_divide_le (embed : Fin n ↪ α) (p : Piece n) :
    Complexity[a, divide embed p] ≤ bound n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [divide, bound]
    | 2 =>
      rw [divide, Prog.time_bind, (Core.run_embed a embed ..).2, bound]
      have h := Core.time_run_le (restrict a embed) 0 p.cache p.components
      split <;> simpa only [Prog.time_pure, add_zero, coreCost] using h
    | k + 3 =>
      rw [divide, bound]
      apply time_finish_le
      intro xs q
      rw [share]
      split
      · rename_i ok
        simp only [Prog.time_bind, Prog.time_pure, add_zero]
        exact (ih xs.length ok.2 _ _).trans (bound_mono (Nat.le_of_lt_succ ok.2))
      · exact cost_nonneg _

variable (n : ℕ) [NeZero n] (a : AllocInstance (Fin n) UnitI)

@[simp] public theorem time_run_one (a : AllocInstance (Fin 1) UnitI) :
    Complexity[a, run 1] = 0 := by simp [run]

/-- At most one initial evaluation per agent in addition to the cached division. -/
public theorem time_run_le : Complexity[a, run n] ≤ (⟨n, 0⟩ : RWCosts) + bound n := by
  rw [run]
  split
  · exact cost_nonneg _
  · rw [Prog.time_bind, time_initRows, List.length_finRange, List.length_singleton, mul_one]
    exact add_le_add le_rfl (time_divide_le ..)

end EnvyFreeCake.Main
