/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.GoLeft.Program
import all Envyfreecakecutting.GoLeft.Program

/-!
# Query cost of GoLeft

Comparing snapshots, freezing awards and choosing an exchange use stored values. The only
queries in GoLeft come from dividing a pool of strips among a smaller group. Each attachment
requires one such division.
-/

namespace EnvyFreeCake.GoLeft

open Algolean.Algorithms Extraction

variable {tape : List UnitI}

variable {n : ℕ} {α : Type} (a : AllocInstance α UnitI) (share : Share n α) (bound : RWCosts)

private theorem time_attach_le (order : Fin n → List (Fin n)) (m : Move n) (hm : m.offered < n - 1)
    (rounds : List (Snapshot n)) (d : Division n)
    (cost : ∀ {tape}, ∀ agents : List (Fin n), agents.length < n → ∀ pool,
      Complexity[a, tape, share agents pool] ≤ bound) :
    Complexity[a, tape, attach share order m rounds d] ≤ bound := by
  simp only [attach, Replay.time_bind, Replay.time_pure, add_zero]
  apply cost
  simp only [List.length_take]
  omega

private theorem time_execute_le (order : Fin n → List (Fin n)) (moves : List (Move n))
    (last : Move n) (rounds : List (Snapshot n)) (d : Division n)
    (proper : ∀ m ∈ moves, m.offered < n - 1)
    (cost : ∀ {tape}, ∀ agents : List (Fin n), agents.length < n → ∀ pool,
      Complexity[a, tape, share agents pool] ≤ bound) :
    Complexity[a, tape, execute share order moves last rounds d] ≤ moves.length • bound := by
  induction moves generalizing tape rounds d with
  | nil => simp [execute]
  | cons m moves ih =>
    simp only [execute, Replay.time_bind, List.length_cons, succ_nsmul']
    have step := time_attach_le (tape := tape)
      a share bound order m (proper _ List.mem_cons_self) rounds d cost
    have tail := ih (tape := tape.drop Complexity[a, tape, attach share order m rounds d].marks)
      Value[a, tape, attach share order m rounds d].1
      Value[a, tape, attach share order m rounds d].2
        (fun m h ↦ proper m (List.mem_cons_of_mem _ h))
    exact ⟨Nat.add_le_add step.1 tail.1, Nat.add_le_add step.2 tail.2⟩

/-- Even on arbitrary snapshots, a successful schedule can spend at most one
smaller call per nonowner per family. An unsuccessful schedule spends nothing. -/
public theorem time_run_le_of_share (rounds : List (Snapshot n)) (rest : Piece n)
    (cost : ∀ {tape}, ∀ agents : List (Fin n), agents.length < n → ∀ pool,
      Complexity[a, tape, share agents pool] ≤ bound)
    (previous : Alloc (Fin n) UnitI := Allocation.empty _ _) :
    Complexity[a, tape, run share rounds rest previous] ≤ (n * (n - 1)) • bound := by
  simp only [run]
  split
  · simp
  · split
    · simp
    · rename_i plan hp
      obtain ⟨len, steps⟩ := schedule_bound hp
      simp only [Replay.time_bind, Replay.time_pure, add_zero]
      exact (time_execute_le a share bound _ _ _ _ _ steps cost).trans
        ⟨Nat.mul_le_mul_right _ len, Nat.mul_le_mul_right _ len⟩

/-- At most n(n − 1) smaller divisions are called on valid extraction orders. -/
public theorem time_run_le (rounds : List (Snapshot n)) (rest : Piece n)
    (_short : ∀ s ∈ rounds, ∃ i, (s.order i).length < n - 1)
    (_lengths : ∀ s ∈ rounds, ∀ i, (s.order i).length ≤ n - 1)
    (cost : ∀ {tape}, ∀ agents : List (Fin n), agents.length < n → ∀ pool,
      Complexity[a, tape, share agents pool] ≤ bound)
    (previous : Alloc (Fin n) UnitI := Allocation.empty _ _) :
    Complexity[a, tape, run share rounds rest previous] ≤ (n * (n - 1)) • bound :=
  time_run_le_of_share a share bound rounds rest cost previous

end EnvyFreeCake.GoLeft
