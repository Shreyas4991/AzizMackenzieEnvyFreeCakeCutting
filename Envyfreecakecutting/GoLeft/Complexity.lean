/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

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

variable {n : ℕ} (a : AllocInstance (Fin n) UnitI) (share : Share n) (bound : RWCosts)

private theorem time_attach_le (order : Fin n → List (Fin n)) (m : Move n) (hm : m.offered < n - 1)
    (rounds : List (Snapshot n)) (d : Division n)
    (cost : ∀ agents : List (Fin n), agents.length < n → ∀ pool,
      Complexity[a, share agents pool] ≤ bound) :
    Complexity[a, attach share order m rounds d] ≤ bound := by
  simp only [attach, Prog.time_bind, Prog.time_pure, add_zero]
  apply cost
  simp only [List.length_take]
  omega

private theorem time_execute_le (order : Fin n → List (Fin n)) (moves : List (Move n))
    (last : Move n) (rounds : List (Snapshot n)) (d : Division n)
    (proper : ∀ m ∈ moves, m.offered < n - 1)
    (cost : ∀ agents : List (Fin n), agents.length < n → ∀ pool,
      Complexity[a, share agents pool] ≤ bound) :
    Complexity[a, execute share order moves last rounds d] ≤ moves.length • bound := by
  induction moves generalizing rounds d with
  | nil => simp [execute]
  | cons m moves ih =>
    simp only [execute, Prog.time_bind, List.length_cons, succ_nsmul']
    have step := time_attach_le a share bound order m (proper _ List.mem_cons_self) rounds d cost
    have tail := ih Value[a, attach share order m rounds d].1
      Value[a, attach share order m rounds d].2 (fun m h ↦ proper m (List.mem_cons_of_mem _ h))
    exact ⟨Nat.add_le_add step.1 tail.1, Nat.add_le_add step.2 tail.2⟩

/-- At most n(n − 1) smaller divisions are called on valid extraction orders. -/
public theorem time_run_le (rounds : List (Snapshot n)) (rest : Piece n)
    (short : ∀ s ∈ rounds, ∃ i, (s.order i).length < n - 1)
    (lengths : ∀ s ∈ rounds, ∀ i, (s.order i).length ≤ n - 1)
    (cost : ∀ agents : List (Fin n), agents.length < n → ∀ pool,
      Complexity[a, share agents pool] ≤ bound) :
    Complexity[a, run share rounds rest] ≤ (n * (n - 1)) • bound := by
  simp only [run]
  split
  · simp
  · rename_i s hs
    have mem := List.mem_of_find?_eq_some hs
    obtain ⟨plan, hp, len, _, _, steps⟩ := schedule_spec s.order (short _ mem)
    rw [hp]
    simp only [Prog.time_bind, Prog.time_pure, add_zero]
    apply (time_execute_le a share bound _ _ _ _ _ steps cost).trans
    have hlen : plan.attachments.length ≤ n * (n - 1) := len.trans (by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ lengths s mem i))
    exact ⟨Nat.mul_le_mul_right _ hlen, Nat.mul_le_mul_right _ hlen⟩

end EnvyFreeCake.GoLeft
