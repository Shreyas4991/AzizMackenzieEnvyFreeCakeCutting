/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/
module

public import Envyfreecakecutting.Execution.Replay
import all Envyfreecakecutting.Execution.Replay
public import Envyfreecakecutting.Extraction.Loop.PreparationVerification
public import Envyfreecakecutting.Extraction.Complexity
public import Envyfreecakecutting.Discrepancy.Complexity
import all Envyfreecakecutting.Extraction.Attempt
import all Envyfreecakecutting.Extraction.Loop.Program
import all Envyfreecakecutting.Extraction.Loop.Preparation

/-!
# Query cost of preparing saved rounds

Each visit either gives one cutter extra turns or marks saved awards and handles one dispute.
At most two continuing visits per comparison and one final visit are needed. Preparing the
rounds also pays for the Core calls that generated them.
-/

namespace EnvyFreeCake.Extraction.Loop

open Algolean.Algorithms Core.Sweep SubCore.Recursive

variable {tape : List UnitI}

variable {n : ℕ} (a : AllocInstance (Fin n) UnitI)

local instance orderedCosts : IsOrderedAddMonoid RWCosts where
  add_le_add_left _ _ h _ := ⟨Nat.add_le_add_right h.1 _, Nat.add_le_add_right h.2 _⟩

private theorem cost_nonneg (b : RWCosts) : 0 ≤ b := ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- Evaluation and mark budget for one Core call on a cached residue. -/
public def coreCost (n : ℕ) : RWCosts :=
  let k := n - 1 + markBound n (n - 1)
  ⟨n * k, k⟩

/-- Marking every award and making two blocks of Core calls per agent bounds one visit. -/
public def visitCost (n awards block : ℕ) : RWCosts :=
  (awards * (n - 1)) • (⟨n, 1⟩ : RWCosts) + (2 * (n * block)) • coreCost n

private theorem time_shrink_le (i : Fin n) (bonus upper : ℝ) (fuel : ℕ)
    (A : Alloc (Fin n) UnitI) (p : Piece n) :
    Complexity[a, tape, shrink i bonus upper fuel A p] ≤ fuel • coreCost n := by
  induction fuel generalizing tape A p with
  | zero => simp [shrink]
  | succ k ih =>
    rw [shrink, succ_nsmul']
    split
    · simpa only [Replay.time_pure] using cost_nonneg _
    · simp only [Replay.time_bind]
      have step := time_iterate_le (tape := tape) a [i] p.cache p.components
      simp only [List.length_cons, List.length_nil, zero_add, one_nsmul] at step
      apply add_le_add step
      split
      · exact cost_nonneg _
      · apply ih

private theorem time_attempt_le (rs : List (ℕ × Core.Result n)) (p : Piece n) (block : ℕ) :
    Complexity[a, tape, attempt rs p block] ≤ visitCost n (awardsOf rs).length block := by
  rw [attempt, Replay.time_bind, visitCost]
  apply add_le_add (time_extract_le ..)
  split
  · split <;> exact cost_nonneg _
  · simp only [Replay.time_bind]
    rename_i strip rest exec
    have step := Discrepancy.time_run_le (tape := Replay.remaining exec) a strip rest block
    split <;> first | simpa only [Replay.time_pure, add_zero, coreCost] using step
                    | split <;> simpa only [Replay.time_pure, add_zero, coreCost] using step

private theorem time_visit_le (rs : List (ℕ × Core.Result n)) (block fuel : ℕ)
    (A : Alloc (Fin n) UnitI) (p : Piece n) :
    Complexity[a, tape, visit rs block fuel A p] ≤
      (fuel + 1) • visitCost n (awardsOf rs).length block := by
  let b := visitCost n (awardsOf rs).length block
  have gap {tape : List UnitI} (i : Fin n) (bonus upper : ℝ) (A :
    Alloc (Fin n) UnitI) (p : Piece n) :
      Complexity[a, tape, shrink i bonus upper (2 * block) A p] ≤ b := by
    apply (time_shrink_le ..).trans
    apply (nsmul_le_nsmul_left (cost_nonneg _) (show 2 * block ≤ 2 * (n * block) by
      have := Nat.mul_le_mul_right block (show 1 ≤ n by have := i.isLt; omega)
      omega)).trans
    exact le_add_of_nonneg_left (cost_nonneg _)
  induction fuel generalizing tape A p with
  | _ =>
    rw [visit, succ_nsmul']
    split
    · first
      | exact cost_nonneg _
      | dsimp only
        simp only [Replay.time_bind]
        apply add_le_add (gap ..)
        split <;> first | exact cost_nonneg _ | solve_by_elim
    · simp only [Replay.time_bind]
      apply add_le_add (time_attempt_le ..)
      split <;> first | exact cost_nonneg _ | solve_by_elim

/-- Cost of all attempts and cutter turns on a fixed list of saved rounds. -/
public theorem time_run_le (rs : List (ℕ × Core.Result n)) (block : ℕ) (p : Piece n) :
    Complexity[a, tape, run rs block p] ≤ (2 * (comparisons rs).length + 1) •
      visitCost n (awardsOf rs).length block :=
  time_visit_le ..

@[simp] public theorem length_comparisons (rs : List (ℕ × Core.Result n)) :
    (comparisons rs).length = rs.length * n * n := by
  simp [comparisons, List.length_flatMap, List.map_const']

/-- Query cost of generating all rounds and preparing their common residue. -/
public theorem time_prepare_le [NeZero n] (p : Piece n) :
    let rounds := snapshotCount n
    let awards := rounds * n
    Complexity[a, tape, prepare n p] ≤ rounds • coreCost n +
      (2 * (awards * n) + 1) • visitCost n awards (blockLength n awards) := by
  dsimp only
  rw [prepare, Replay.time_bind, time_iterateWithSnapshots]
  have first := time_iterate_le (tape := tape) a (cutters n) p.cache p.components
  simp only [cutters, List.length_ofFn] at first
  apply add_le_add first
  split
  · exact cost_nonneg _
  · rename_i record exec
    have len : record.snapshots.length = snapshotCount n := by
      simpa [cutters] using length_snapshots_of_all_saved exec
        (fun j hj ↦ by simpa [List.range_eq_range'] using hj)
    simp only [Replay.time_bind]
    have step := time_run_le (tape := tape.drop Complexity[a, tape,
      iterate (cutters n) p.cache p.components].marks)
        a record.snapshots (blockLength n (record.snapshots.length * n))
      (Discrepancy.remainder record.final)
    simp only [length_comparisons, length_awardsOf, len] at step
    split <;> simpa only [Replay.time_pure, add_zero, len] using step

end EnvyFreeCake.Extraction.Loop
